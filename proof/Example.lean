import Billing

/- Generated instance. Item zero is the least significant bit in each row.
   Read each rate as first ID, second ID, first status, second status.
   none protects a receipt type. The checker verifies the displayed numbers. -/
namespace Instance
open Handoff Billing
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
def original : Table := mask [0, 510, 509, 3]
def proposal : Table := mask [0, 510, 445, 3, 481, 345, 213, 109]
def rates : Rates
  | 0, 1, false, false => some 11
  | 0, 1, false, true => some 28
  | 0, 1, true, false => some 45
  | 0, 1, true, true => some 21
  | 0, 2, false, false => some 38
  | 0, 2, false, true => some 14
  | 0, 2, true, false => some 31
  | 0, 2, true, true => some 48
  | 0, 3, false, false => none
  | 0, 3, false, true => some 41
  | 0, 3, true, false => some 17
  | 0, 3, true, true => some 34
  | 0, 4, false, false => some 51
  | 0, 4, false, true => some 27
  | 0, 4, true, false => some 44
  | 0, 4, true, true => some 20
  | 0, 5, false, false => some 37
  | 0, 5, false, true => some 13
  | 0, 5, true, false => some 30
  | 0, 5, true, true => some 47
  | 0, 6, false, false => some 23
  | 0, 6, false, true => some 40
  | 0, 6, true, false => some 16
  | 0, 6, true, true => some 1
  | 0, 7, false, false => some 50
  | 0, 7, false, true => some 26
  | 0, 7, true, false => some 43
  | 0, 7, true, true => some 19
  | 0, 8, false, false => some 36
  | 0, 8, false, true => some 12
  | 0, 8, true, false => some 29
  | 0, 8, true, true => some 46
  | 1, 2, false, false => some 22
  | 1, 2, false, true => some 39
  | 1, 2, true, false => some 15
  | 1, 2, true, true => some 32
  | 1, 3, false, false => some 49
  | 1, 3, false, true => some 25
  | 1, 3, true, false => some 42
  | 1, 3, true, true => some 18
  | 1, 4, false, false => some 35
  | 1, 4, false, true => some 11
  | 1, 4, true, false => some 28
  | 1, 4, true, true => some 45
  | 1, 5, false, false => some 21
  | 1, 5, false, true => some 38
  | 1, 5, true, false => some 14
  | 1, 5, true, true => some 31
  | 1, 6, false, false => some 48
  | 1, 6, false, true => some 2
  | 1, 6, true, false => some 41
  | 1, 6, true, true => some 17
  | 1, 7, false, false => some 34
  | 1, 7, false, true => some 51
  | 1, 7, true, false => some 27
  | 1, 7, true, true => some 44
  | 1, 8, false, false => some 20
  | 1, 8, false, true => some 37
  | 1, 8, true, false => some 13
  | 1, 8, true, true => some 30
  | _, _, _, _ => none

theorem start_ok : Stage original 4 0 8 := by
  have all : ∀ a b : Fin 9, a.val < 2 → a.val < b.val → ∀ u v : Bool,
      ∃ r : Fin 4, original r a = u ∧ original r b = v := by decide +kernel
  have edge (a b : Nat) (ha : a < 2) (hb : b ≤ 8) (h : a < b) : Covers original 4 a b := by
    intro x y
    obtain ⟨r,p,q⟩ := all ⟨a,by omega⟩ ⟨b,by omega⟩ ha h x y
    exact ⟨r.val,r.isLt,p,q⟩
  exact ⟨edge 0 1 (by omega) (by omega) (by omega),
    fun v l u => ⟨edge _ _ (by omega) u (by omega), edge _ _ (by omega) u (by omega)⟩⟩

theorem minimum : optimal rates original proposal 3 := by
  apply certify start_ok
  · apply sound
    unfold Check
    decide +kernel
  · decide +kernel
  · decide +kernel

end Instance
