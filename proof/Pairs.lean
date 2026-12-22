import Parts
import Review

namespace Pairs
open Handoff Family Cube Defense Packing Palette Parts

def classes (sizes : List Nat) (i : Nat) : Nat :=
  match sizes with
  | [] => 0
  | s :: ss => if i < s then 0 else 1 + classes ss (i-s)

def part (sizes : List Nat) (i : Nat) := classes sizes (i-2)

def Check (f : Nat → Nat) (last q : Nat) :=
  (∀ i : Fin (last+1), 2≤i.val → f i.val<q) ∧
  ∀ j k : Fin q, j.val≤k.val → pop f k.val (last+1) ≤ pop f j.val (last+1)

theorem ordered {last q} {f : Nat → Nat} (x : Check f last q) : Desc f last q := by
  exact ⟨fun i a b => x.1 ⟨i,by omega⟩ a, fun j k a b => x.2 ⟨j,by omega⟩ ⟨k,b⟩ a⟩

def a := part [4,4,4,2,2,2,2]
def b := part [4,4,3,3,3,2,1]

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem first {T} (old : Stage T 4 0 21) : Exact (graph a) T 21 1 14 := by
  have d : Check a 21 7 := by unfold Check; decide +kernel
  have eq : bill a 21 1 = 14 := by decide +kernel
  rw [← eq]
  exact multipartite (by decide) old (by decide) (by decide) (ordered d)

theorem second {T} (old : Stage T 4 0 21) : Exact (graph b) T 21 1 13 := by
  have d : Check b 21 7 := by unfold Check; decide +kernel
  have eq : bill b 21 1 = 13 := by decide +kernel
  rw [← eq]
  exact multipartite (by decide) old (by decide) (by decide) (ordered d)

theorem shared_start : ∃ T, Stage T 4 0 21 ∧ Exact (graph a) T 21 1 14 ∧
    Exact (graph b) T 21 1 13 :=
  ⟨Review.start,Review.starts_exist 21,first (Review.starts_exist 21),second (Review.starts_exist 21)⟩

end Pairs
