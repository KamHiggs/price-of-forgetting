import Curve

/-! A full b-bit alphabet has 2^b rows. Therefore the even-row result
    answers the fixed-width feasibility question for every bit budget. -/
namespace Upgrade
open Handoff Cube Family
noncomputable section

def fitsBits (k bits limit : Nat) : Prop :=
  2 ≤ bits ∧
  (if bits=2 then k=1 else
    let m := (2^bits-4)/2
    k+2 ≤ bin (3+2*m) (m+1) ∧ price k m ≤ limit)

theorem four {T : Table} {last limit : Nat} (lo : 2≤last) (old : Stage T 4 0 last) :
    (∃ U, Complete U 4 last ∧ totalFee T U (last+1) ≤ limit) ↔ last-1=1 := by
  constructor
  · rintro ⟨U,new,_⟩
    have a := necessary (m:=0) new
    change last+1 ≤ 3 at a
    omega
  · intro h
    have e : last=2 := by omega
    subst last
    refine ⟨T,?_,?_⟩
    · intro i j l u
      have c : (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=1 ∧ j=2) := by omega
      rcases c with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact old.1
      · exact (old.2 _ (by omega) (by omega)).1
      · exact (old.2 _ (by omega) (by omega)).2
    · have none (a b n : Nat) : tally (affected T T a b) n=0 := by
        induction n with
        | zero => rfl
        | succ n ih => rw [tally,ih]; simp [affected]
      simp [totalFee,losses,none]

theorem fixed_width {T : Table} {last bits limit : Nat} (lo : 2≤last) (old : Stage T 4 0 last) :
    (∃ U, Complete U (2^bits) last ∧ totalFee T U (last+1) ≤ limit) ↔
      fitsBits (last-1) bits limit := by
  by_cases low : bits<2
  · have small : 2^bits < 4 := by
      rcases (show bits=0 ∨ bits=1 by omega) with e|e <;> subst bits <;> decide
    constructor
    · rintro ⟨U,new,_⟩
      have h : Stage U (2^bits) 0 last :=
        ⟨new 0 1 (by omega) (by omega),fun i l u =>
          ⟨new 0 i (by omega) u,new 1 i (by omega) u⟩⟩
      have := (next_lock (initial U last) (normalized_stage h) lo (by omega)).1
      omega
    · exact fun h => False.elim (by have := h.1; omega)
  by_cases just : bits=2
  · subst bits
    simpa [fitsBits] using (four (limit:=limit) lo old)
  have even : ∃ m, 0<m ∧ 2^bits=4+2*m := by
    obtain ⟨j,rfl⟩ : ∃ j, bits=j+3 := ⟨bits-3,by omega⟩
    have pos : 0<2^j := Nat.pow_pos (by decide)
    refine ⟨4*2^j-2,by omega,?_⟩
    rw [Nat.pow_add]
    omega
  obtain ⟨m,hm,e⟩ := even
  unfold fitsBits
  rw [if_neg just,e,show (4+2*m-4)/2=m by omega,show last-1+2=last+1 by omega]
  have h : 2 ≤ bits := by omega
  simp only [h,true_and]
  exact attainable hm lo old
end
end Upgrade
