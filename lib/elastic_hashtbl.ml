type 'a slot =
  | Empty
  | Occupied of
      { key : int
      ; value : 'a
      ; batch : int
      }

type 'a subarray =
  { level : int
  ; mutable data : 'a slot array
  ; mutable num_occupied : int
  }

type 'a t =
  { mutable subarrays : 'a subarray array
  ; mutable current_batch : int
  ; hash_funs : (int -> int) array
  ; phi : int -> int -> int
  ; delta : float
  }

let create () =
  let phi i j = ((i + j) * (i + j + 1) / 2) + j in
  { subarrays =
      [| { level = 0; data = Array.make 8 Empty; num_occupied = 4 }
       ; { level = 1; data = Array.make 4 Empty; num_occupied = 2 }
       ; { level = 2; data = Array.make 2 Empty; num_occupied = 0 }
      |]
  ; current_batch = 0
  ; hash_funs =
      Array.init 32 (fun k ->
        fun x -> (x + (k * 73856093)) lxor ((x + (k * 73856093)) lsr 16) * 0x7feb352d)
  ; phi
  ; delta = 0.5
  }
;;

let fullness subarray =
  float_of_int subarray.num_occupied /. float_of_int (Array.length subarray.data)
;;

let print_state table =
  Printf.(
    printf "\n--- Hashtable State ---\n";
    Array.iteri
      (fun i subarray ->
         let full_pct = fullness subarray *. 100. in
         printf
           "A_%d (size=%d): %d/%d (%.1f%%) "
           i
           (Array.length subarray.data)
           subarray.num_occupied
           (Array.length subarray.data)
           full_pct;
         Array.iter
           (function
             | Empty -> printf "_ "
             | Occupied { key; _ } -> printf "%d " key)
           subarray.data;
         printf "\n")
      table.subarrays;
    printf "---\n\n")
;;

let insert table x =
  let open Printf in
  printf "+=== INSERT %d ===+\n" x;
  let level_i = 0 in
  let fullness_i = fullness table.subarrays.(0) in
  let fullness_i1 = fullness table.subarrays.(1) in
  printf "A_0 Fullness: %.2f, A_1 Fullness: %.2f\n" fullness_i fullness_i1;
  (* Bestimme welcher Fall *)
  let cond1 = fullness_i > table.delta /. 2. in
  let cond2 = fullness_i1 > 0.25 in
  printf "Condition 1 (ε₁ > δ/2): %.2f > %.2f? %b\n" fullness_i (table.delta /. 2.) cond1;
  printf "Condition 2 (ε₂ > 0.25): %.2f > 0.25? %b\n" fullness_i1 cond2;
  if cond1 && cond2
  then (
    (* FALL 1: Normal Case *)
    printf "→ CASE 1: (Normal Case):\n";
    let max_probes =
      let inv_eps = 1. /. Float.max 0.01 fullness_i in
      int_of_float (Float.log inv_eps /. Float.log 2.) + 2
    in
    printf "Max probes in A_0: %d\n" max_probes;
    let inserted = ref false in
    let probe_j = ref 1 in
    while !probe_j <= max_probes && not !inserted do
      let flat_index = table.phi level_i !probe_j in
      let hash_func = table.hash_funs.(flat_index mod 32) in
      let pos = hash_func x mod Array.length table.subarrays.(0).data in
      printf
        "  Probe j=%d: φ(%d,%d)=%d → pos=%d: "
        !probe_j
        level_i
        !probe_j
        flat_index
        pos;
      (match table.subarrays.(0).data.(pos) with
       | Empty ->
         printf "[FREE] ✓ Inserted!\n";
         table.subarrays.(0).data.(pos)
         <- Occupied { key = x; value = (); batch = table.current_batch };
         table.subarrays.(0).num_occupied <- table.subarrays.(0).num_occupied + 1;
         inserted := true
       | Occupied { key = k; _ } -> printf "[Occupied: %d]\n" k);
      incr probe_j
    done;
    if not !inserted
    then (
      printf "  → All probes in A_0 failed. Fallback to A_1...\n";
      let pos_backup = table.hash_funs.(0) x mod Array.length table.subarrays.(1).data in
      match table.subarrays.(1).data.(pos_backup) with
      | Empty ->
        printf "  → Inserted in A_1 at pos %d\n" pos_backup;
        table.subarrays.(1).data.(pos_backup)
        <- Occupied { key = x; value = (); batch = table.current_batch };
        table.subarrays.(1).num_occupied <- table.subarrays.(1).num_occupied + 1
      | Occupied _ ->
        printf "  → A_1 also full, fallback to to A_2...\n";
        let pos_backup2 =
          table.hash_funs.(1) x mod Array.length table.subarrays.(2).data
        in
        table.subarrays.(2).data.(pos_backup2)
        <- Occupied { key = x; value = (); batch = table.current_batch };
        table.subarrays.(2).num_occupied <- table.subarrays.(2).num_occupied + 1))
  else if not cond1
  then (
    printf "→ CASE 2 (A_0 too full): Inserting into A_1\n";
    let pos = table.hash_funs.(0) x mod Array.length table.subarrays.(1).data in
    table.subarrays.(1).data.(pos)
    <- Occupied { key = x; value = (); batch = table.current_batch };
    table.subarrays.(1).num_occupied <- table.subarrays.(1).num_occupied + 1)
  else (
    printf "→ CASE 3 (A_1 too full): Inserting into A_0 with uniform probing\n";
    let pos = table.hash_funs.(0) x mod Array.length table.subarrays.(0).data in
    match table.subarrays.(0).data.(pos) with
    | Empty ->
      table.subarrays.(0).data.(pos)
      <- Occupied { key = x; value = (); batch = table.current_batch };
      table.subarrays.(0).num_occupied <- table.subarrays.(0).num_occupied + 1
    | Occupied _ -> printf "  Collision! (Skipped for demo)\n");
  printf "+===============+\n";
  print_state table
;;

let find table x =
  let open Printf in
  printf "+=== FIND %d ===+\n" x;
  let found = ref false in
  Array.iteri
    (fun level subarray ->
       printf "Search in A_%d:\n" level;
       let array_size = Array.length subarray.data in
       let max_probes_search = if fullness subarray > 0.8 then 8 else 4 in
       let j = ref 1 in
       while !j <= max_probes_search && not !found do
         let flat_index = table.phi level !j in
         let hash_func = table.hash_funs.(flat_index mod 32) in
         let pos = hash_func x mod array_size in
         printf "  j=%d: φ(%d,%d)=%d → pos=%d: " !j level !j flat_index pos;
         (match subarray.data.(pos) with
          | Empty -> printf "[empty]\n"
          | Occupied { key = k; _ } when k = x ->
            printf "[FOUND! ✓✓✓]\n";
            found := true
          | Occupied { key = k; _ } -> printf "[Occupied by %d]\n" k);
         incr j
       done)
    table.subarrays;
  if !found then printf "+=== SUCCESS ===+\n" else printf "+=== NOT FOUND ===+\n";
  !found
;;

let () =
  let open Printf in
  let table = create () in
  (* Initialisiere mit bekannten Werten *)
  table.subarrays.(0).data.(0) <- Occupied { key = 10; value = (); batch = 0 };
  table.subarrays.(0).data.(1) <- Occupied { key = 20; value = (); batch = 0 };
  table.subarrays.(0).data.(3) <- Occupied { key = 5; value = (); batch = 0 };
  table.subarrays.(0).data.(4) <- Occupied { key = 30; value = (); batch = 0 };
  table.subarrays.(1).data.(0) <- Occupied { key = 15; value = (); batch = 0 };
  table.subarrays.(1).data.(2) <- Occupied { key = 7; value = (); batch = 0 };
  print_state table;
  insert table 42;
  print_state table;
  let found = find table 42 in
  printf "%B\n" found;
  printf "\n";
  let found = find table 99 in
  printf "%B\n" found;
  insert table 99;
  print_state table;
  let found = find table 99 in
  printf "%B\n" found
;;
