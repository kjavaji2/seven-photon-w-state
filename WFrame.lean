/- Signal coordinates, dual functionals, and the complementary permanent equations. -/
import WPolar
import WSingle

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace WMin

structure Frame (P : I → S) (D : I → E) : Prop where
  dual : ∀ i, ∃ f : S →ₗ[K] K, ∀ j, f (P j) = if i=j then 1 else 0
  span : ∀ f : S →ₗ[K] K, (∀ i, f (P i) = 0) → ∀ x, f x = 0
  self : ∀ i, Orth (P i) (P i)
  matchT : ∀ a b c d e f : I, [a,b,c,d,e,f].Nodup → W (P a) (P b) (P c) = T (D d) (D e) (D f)

variable {P : I → S} {D : I → E} {u p v w z r : I}
lemma Frame.ind (h : Frame P D) (e : u ≠ p) : Ind (P u) (P p) := by
  intro s t a
  obtain ⟨f,hf⟩ := h.dual u
  obtain ⟨g,hg⟩ := h.dual p
  exact ⟨by simpa [lc,hf,e] using congrArg f a,by simpa [lc,hg,Ne.symm e] using congrArg g a⟩
lemma Frame.disjoint (h : Frame P D) (a : v ≠ u) (b : v ≠ p) (c : w ≠ u) (d : w ≠ p)
    (e : v ≠ w) {s t l m : K} (he : lc s (P v) t (P w) = lc l (P u) m (P p)) : s=0 ∧ t=0 := by
  obtain ⟨f,hf⟩ := h.dual v
  obtain ⟨g,hg⟩ := h.dual w
  exact ⟨by simpa [lc,hf,a,b,e] using congrArg f he,by simpa [lc,hg,c,d,Ne.symm e] using congrArg g he⟩

lemma Frame.orth (h : Frame P D) {a b : S} (e : ∀ i, W a b (P i) = 0) : Orth a b :=
  h.span (wc a b) e

lemma Frame.allzero (h : Frame P D) {x : S} (e : ∀ i j, W x (P i) (P j)=0) : x=0 := by
  apply nondeg
  intro v w
  rw [wf]
  apply h.orth
  intro i
  rw [wf]
  exact h.orth (e i) w

lemma cover {a b c d e f : I} (h : [a,b,c,d,e,f].Nodup) (i : I) :
    i=a ∨ i=b ∨ i=c ∨ i=d ∨ i=e ∨ i=f := by
  have q := Finset.eq_univ_of_card (s:=[a,b,c,d,e,f].toFinset)
    (by rw [List.toFinset_card_of_nodup h]; rfl)
  have k : i ∈ [a,b,c,d,e,f].toFinset := by rw [q]; exact Finset.mem_univ i
  simpa using k
lemma Frame.hit (h : Frame P D) (j : Fin 3) : ∃ i, Rail j (P i) := by
  by_contra hh
  have t := h.span (LinearMap.proj (R:=K) (φ:=fun _ : I => K) (X j))
    (fun i => by
      change P i (X j) = 0
      by_contra ne
      exact hh ⟨i,railAt (h.self i) j ne⟩) (fun _ => 1)
  exact one_ne_zero (show (1:K) = 0 from t)
end WMin
