/- Pigeonhole argument selecting the two pairs, or the three pure directions. -/
import WDPair
import WSPair

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace WMin

variable {P : I → S} {D : I → E} {u p v w : I} {i : Fin 3}
open Finset
lemma Frame.noThird (h : Frame P D) (hu : Rail i (P u)) (hp : Rail i (P p))
    (e : u ≠ p) (a : v ≠ u) (b : v ≠ p) (hv : Rail i (P v)) : False := by
  obtain ⟨s,t,g⟩ := planeSpan hu.2 hp.2 hv.2 (h.ind e)
  obtain ⟨l,hl⟩ := h.dual v
  have q := congrArg l g
  simp [lc,hl,a,b] at q

lemma color (h : Orth (P v) (P v)) : ∃ j : Option (Fin 3),
    match j with
    | none => Pure (P v)
    | some k => Rail k (P v) := by
  by_cases h0 : P v 0 = 0
  · by_cases h1 : P v 1 = 0
    · by_cases h2 : P v 2 = 0
      · exact ⟨none,h0,h1,h2⟩
      exact ⟨some 2,in2 h2 h⟩
    exact ⟨some 1,in1 h1 h⟩
  exact ⟨some 0,in0 h0 h⟩

lemma Frame.noRepeat (h : Frame P D) (hu : Rail i (P u)) (hp : Rail i (P p)) (e : u ≠ p) : False := by
  choose col hc using fun j => color (h.self j)
  let A : Finset I := univ \ {u,p}
  let B : Finset (Option (Fin 3)) := univ.erase (some i)
  have size : A.card = 4 := by
    dsimp only [A]
    rw [card_sdiff (subset_univ _)]
    simp [e,I]
  have sz : B.card = 3 := by simp [B,card_erase_of_mem]
  have out (j : I) (hj : j ∈ A) : j ≠ u ∧ j ≠ p := by simpa [A] using hj
  have maps (j : I) (hj : j ∈ A) : col j ∈ B := by
    apply mem_erase.mpr
    refine ⟨?_,mem_univ _⟩
    intro q
    have g := hc j
    rw [q] at g
    exact h.noThird hu hp e (out j hj).1 (out j hj).2 g
  obtain ⟨v,hv,w,hw,vw,g⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (by rw [sz,size]; decide : B.card < A.card) maps
  have hvw : Orth (P v) (P w) := by
    have c := hc v
    have d := hc w
    rw [g] at c
    cases a : col w with
    | none =>
      rw [a] at c d
      exact pureOrth c d
    | some m =>
      rw [a] at c d
      exact suppOrth (i:=m) (show Rail m (P v) from c).2 (show Rail m (P w) from d).2
  obtain ⟨vu,vp⟩ := out v hv
  obtain ⟨wu,wp⟩ := out w hw
  have rest : (A \ {v,w}).card = 2 := by
    rw [card_sdiff (by intro j hj; simp at hj; rcases hj with rfl | rfl <;> assumption : ({v,w} : Finset I) ⊆ A),size]
    simp [vw]
  obtain ⟨z,r,zr,eq⟩ := card_eq_two.mp rest
  have inside (j : I) (hj : j ∈ A \ {v,w}) : j ≠ u ∧ j ≠ p ∧ j ≠ v ∧ j ≠ w := by
    simpa [A,and_assoc] using hj
  obtain ⟨zu,zp,zv,zw⟩ := inside z (by rw [eq]; simp)
  obtain ⟨ru,rp,rv,rw'⟩ := inside r (by rw [eq]; simp)
  have nd : [u,p,v,w,z,r].Nodup := by
    simp [e,zr,vw,Ne.symm vu,Ne.symm vp,Ne.symm wu,Ne.symm wp,Ne.symm zu,Ne.symm zp,
      Ne.symm zv,Ne.symm zw,Ne.symm ru,Ne.symm rp,Ne.symm rv,Ne.symm rw']
  exact h.doubleImpossible nd hu hp hvw

theorem noFrame (h : Frame P D) : False := by
  obtain ⟨a,ha⟩ := h.hit 0
  obtain ⟨b,hb⟩ := h.hit 1
  obtain ⟨c,hc⟩ := h.hit 2
  have ab : a ≠ b := by intro q; subst b; exact hb.1 (ha.2 1 (by decide) (by decide))
  have ac : a ≠ c := by intro q; subst c; exact hc.1 (ha.2 2 (by decide) (by decide))
  have bc : b ≠ c := by intro q; subst c; exact hc.1 (hb.2 2 (by decide) (by decide))
  let R : Finset I := univ \ {a,b,c}
  have size : R.card = 3 := by
    dsimp only [R]
    rw [card_sdiff (subset_univ _)]
    simp [ab,ac,bc,I]
  obtain ⟨d,e,f,de,df,ef,eq⟩ := card_eq_three.mp size
  have out (j : I) (hj : j ∈ R) : j ≠ a ∧ j ≠ b ∧ j ≠ c := by simpa [R] using hj
  have clean (j : I) (hj : j ∈ R) : Pure (P j) := by
    obtain ⟨ja,jb,jc⟩ := out j hj
    refine ⟨?_,?_,?_⟩
    · by_contra x; exact h.noRepeat (in0 x (h.self j)) ha ja
    · by_contra x; exact h.noRepeat (in1 x (h.self j)) hb jb
    · by_contra x; exact h.noRepeat (in2 x (h.self j)) hc jc
  have hd : d ∈ R := by rw [eq]; simp
  have he : e ∈ R := by rw [eq]; simp
  have hf : f ∈ R := by rw [eq]; simp
  obtain ⟨da,db,dc⟩ := out d hd
  obtain ⟨ea,eb,ec⟩ := out e he
  obtain ⟨fa,fb,fc⟩ := out f hf
  apply h.singleImpossible _ ha hb hc (clean d hd) (clean e he) (clean f hf)
  simp [ab,ac,bc,de,df,ef,Ne.symm da,Ne.symm db,Ne.symm dc,Ne.symm ea,Ne.symm eb,Ne.symm ec,
    Ne.symm fa,Ne.symm fb,Ne.symm fc]
end WMin
