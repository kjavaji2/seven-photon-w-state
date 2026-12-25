/- Two x-bearing basis directions in one pair. The two singular slices argument. -/
import WBasic

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace WMin

def combo (a b c : E) (q : E) : E := lc (q 0) a (q 1) b + q 2 • c
def tri (a b c : E) : E →ₗ[K] E where
  toFun := combo a b c
  map_add' := by intros; funext i; simp [combo,smul_eq_mul]; ring
  map_smul' := by intros; funext i; simp [combo,smul_eq_mul]; ring

lemma onto {F : E →ₗ[K] E} (h : ∀ x, F x = 0 → x = 0) : Function.Surjective F :=
  LinearMap.surjective_of_injective (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h))

lemma span3 {a b c : E} (h : ∀ q, combo a b c q = 0 → q = 0) (x : E) :
    ∃ q, combo a b c q = x := onto (F:=tri a b c) h x
lemma tcombo (u v a b c q : E) :
    T u v (combo a b c q) = q 0*T u v a + q 1*T u v b + q 2*T u v c := by
  simp only [T,combo,Pi.add_apply,Pi.smul_apply,smul_eq_mul,lc_at]; ring

lemma inPlane {v w p a b : E} (hi : Ind v w) (hn : ¬∀ x, T a b x = 0)
    (h : T a b v = 0) (k : T a b w = 0) (e : T a b p = 0) :
    ∃ s t, lc s v t w = p := by
  by_contra hh
  apply hn
  intro x
  have hh' : ∀ q, combo v w p q = 0 → q = 0 := by
    intro q hq
    by_cases hz : q 2 = 0
    · simp [combo,hz] at hq
      obtain ⟨s,t⟩ := hi _ _ hq
      funext i; fin_cases i
      · exact s
      · exact t
      · exact hz
    exfalso
    apply hh
    refine ⟨-(q 0)/q 2, -(q 1)/q 2, ?_⟩
    funext i
    have hqi := congrFun hq i
    simp [combo,smul_eq_mul] at hqi
    simp only [lc_at]
    field_simp
    linear_combination -(q 2)*hqi
  obtain ⟨q,rfl⟩ := span3 hh' x
  simp [tcombo,h,k,e]

/-- Necessary structure when one rail has two x-bearing directions. -/
structure Double (u p v w z r : E) (A B : K) : Prop where
  ha : A ≠ 0
  hb : B ≠ 0
  uv : T u p z = 0
  ur : T u p r = 0
  vz : T v w z = 0
  vr : T v w r = 0
  zu : T z r u = 0
  zp : T z r p = 0
  zv : T z r v = 0
  zw : T z r w = 0
  regular : ∀ s t, s*A+t*B ≠ 0 → boxD (lc s u t p) v w z r ≠ 0
  separate : ∀ s t, T (lc s u t p) v w = 0 → T (lc s u t p) z r = 0 →
      T (lc s u t p) v z = 0 → T (lc s u t p) v r = 0 →
      T (lc s u t p) w z = 0 → T (lc s u t p) w r = 0 → s=0 ∧ t=0

variable {u p v w z r : E} {A B : K}
lemma Double.first (h : Double u p v w z r A B) : boxD u v w z r ≠ 0 := by
  simpa [lc] using h.regular 1 0 (by simpa using h.ha)
lemma Double.second (h : Double u p v w z r A B) : boxD p v w z r ≠ 0 := by
  simpa [lc] using h.regular 0 1 (by simpa using h.hb)

lemma Double.zero (h : Double u p v w z r A B) : ∀ x, T z r x = 0 := by
  by_contra hn
  obtain ⟨s,t,hst⟩ := inPlane (box_left h.first) hn h.zv h.zw h.zp
  have e := h.uv
  have f := h.ur
  rw [← hst,tm] at e f
  obtain ⟨hs,ht⟩ := detker h.first e f
  have hp : p = 0 := by rw [← hst,hs,ht]; simp [lc]
  exact h.second (by simp [hp,boxD,det,T])

lemma lcRot (s t : K) (a b : E) : lc s (rot a) t (rot b) = rot (lc s a t b) := by
  funext i; fin_cases i <;> rfl
lemma Double.turn (h : Double u p v w z r A B) :
    Double (rot u) (rot p) (rot v) (rot w) (rot z) (rot r) A B := by
  refine ⟨h.ha,h.hb,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [tRot, h.uv]
  · rw [tRot,h.ur]
  · rw [tRot,h.vz]
  · rw [tRot,h.vr]
  · rw [tRot,h.zu]
  · rw [tRot,h.zp]
  · rw [tRot,h.zv]
  · rw [tRot,h.zw]
  · intro s t; simp only [lcRot,boxD,tRot]; exact h.regular s t
  · intro s t; simp only [lcRot,tRot]; exact h.separate s t

lemma low (hz : z 2 = 0) (hr : r 2 = 0) (hu : u 2 = 0) : boxD u v w z r = 0 := by
  simp only [boxD,det,T,hz,hr,hu]; ring

lemma high (hz : z 2 = 0) (hr : r 2 = 0) (hu : u 0 = 0) (hu' : u 1 = 0)
    (e : det (v 0) (v 1) (w 0) (w 1) = 0) : boxD u v w z r = 0 := by
  simp only [boxD,det,T,hz,hr,hu,hu']
  unfold det at e
  linear_combination -(u 2)^2*(z 0*r 1-z 1*r 0)*e

lemma Double.planar (h : Double u p v w z r A B) (pl : Plane z r) : False := by
  have hz := pl.1
  have hr := pl.2.1
  have hu : u 2 ≠ 0 := fun e => h.first (low hz hr e)
  have hp : p 2 ≠ 0 := fun e => h.second (low hz hr e)
  obtain ⟨c,d⟩ := cut pl h.uv h.ur
  obtain ⟨a,b⟩ := cut pl h.vz h.vr
  have e : det (v 0) (v 1) (w 0) (w 1) = 0 := by
    by_contra hne
    obtain ⟨hw,hv⟩ := detker hne (s:=w 2) (t:=v 2)
      (by linear_combination b) (by linear_combination a)
    have q : lc (p 2) u (-(u 2)) p 2 = 0 := by simp only [lc_at]; ring
    exact hp (h.separate (p 2) (-(u 2)) (by simp [-lc_at,T,q,hv,hw]) (by simp [-lc_at,T,q,hz,hr])
      (by simp [-lc_at,T,q,hv,hz]) (by simp [-lc_at,T,q,hv,hr]) (by simp [-lc_at,T,q,hw,hz]) (by simp [-lc_at,T,q,hw,hr])).1
  have eq1 := not_imp_comm.mp (h.regular (p 2) (u 2))
  have eq2 := not_imp_comm.mp (h.regular (p 2) (-(u 2)))
  simp only [not_not] at eq1 eq2
  have pos := eq1 (high hz hr (by rw [lc_at]; linear_combination d)
    (by rw [lc_at]; linear_combination c) e)
  have neg := eq2 (low hz hr (by rw [lc_at]; ring))
  apply mul_ne_zero hu h.hb
  linear_combination (pos-neg)/2

theorem noDouble (h : Double u p v w z r A B) : False := by
  rcases planes (box_right h.first) h.zero with a|a|a
  · exact h.planar a
  · exact h.turn.planar a
  · exact h.turn.turn.planar a
end WMin
