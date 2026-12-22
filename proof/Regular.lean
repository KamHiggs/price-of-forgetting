import Pairs

/-! Two simple 14-regular targets on the 20 ordinary jobs.
Bit j of row i records the edge from job i+2 to job j+2. -/
namespace Regular
open Handoff Family Cube Defense Packing Palette Layers Parts Pairs

def left : List Nat :=
  [523248,786160,901104,1023984,1007375,1043215,261903,1031439,520445,979071,
   1044702,1032447,870367,968679,868211,667631,286207,569339,98237,196286]

def right : List Nat :=
  [1047024,524144,1044448,915440,1040139,915215,392975,1015565,710911,964862,
   1026302,772055,508923,1001199,670207,401279,802047,589719,112383,225213]

def bit (v : List Nat) (i j : Nat) := (v[i]?.getD 0).testBit j
def target (v : List Nat) : Graph := fun i j => bit v (i-2) (j-2) = true
def degree (v : List Nat) (i : Nat) := sum (fun j => if bit v i j then 1 else 0) 20

/-- Each triangle through i contributes both orders of its other vertices. -/
def twice (v : List Nat) (i : Nat) :=
  sum (fun j => if bit v i j then
    sum (fun k => if bit v i k && bit v j k then 1 else 0) 20 else 0) 20

def insertAsc (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b::xs => if a ≤ b then a::b::xs else b::insertAsc a xs

def Metric (v : List Nat) :=
  (∀ i : Fin 20, bit v i i = false ∧ degree v i = 14) ∧
  (∀ i j : Fin 20, bit v i j = bit v j i) ∧
  (List.range 20 |>.map (twice v)).foldr insertAsc [] =
    [122,124,124,124,126,126,126,126,126,126,126,126,128,130,130,130,130,130,132,132]

def Agree (v : List Nat) (f : Nat → Nat) :=
  ∀ i j : Fin 22, 2≤i.val → i.val<j.val →
    (bit v (i.val-2) (j.val-2) = true → f i.val ≠ f j.val) ∧
    (rank f i.val = rank f j.val → bit v (i.val-2) (j.val-2) = true)

theorem adapt {f v} (d : Pairs.Check f 21 7) (ok : Agree v f) :
    Aligned (target v) 21 7 22 f (rank f) := by
  have a := sortedRows (ordered d)
  refine ⟨⟨a.1.1,?_⟩,?_,a.2.2⟩
  · intro i j u l z
    exact (ok ⟨i,by omega⟩ ⟨j,by omega⟩ u l).1
  intro i j u l z
  exact (ok ⟨i,by omega⟩ ⟨j,by omega⟩ u l).2

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem metrics : Metric left ∧ Metric right := by
  unfold Metric
  decide +kernel

theorem regular_pair {T} (old : Stage T 4 0 21) :
    Exact (target left) T 21 1 14 ∧ Exact (target right) T 21 1 13 := by
  have ca : Pairs.Check a 21 7 := by unfold Pairs.Check; decide +kernel
  have cb : Pairs.Check b 21 7 := by unfold Pairs.Check; decide +kernel
  have u : Agree left a := by unfold Agree; decide +kernel
  have v : Agree right b := by unfold Agree; decide +kernel
  have x : bill a 21 1 = 14 := by decide +kernel
  have y : bill b 21 1 = 13 := by decide +kernel
  rw [← x,← y]
  exact ⟨aligned (by decide) old (by decide) (by decide) (adapt ca u),
         aligned (by decide) old (by decide) (by decide) (adapt cb v)⟩

end Regular
