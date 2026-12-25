/- The polar form of W, its radical, and the classification of square-zero directions. -/
import WBasic

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace WMin

abbrev I := Fin 6
def X : Fin 3 → I := ![0,1,2]
def Y : Fin 3 → I := ![3,4,5]
def W (u v w : S) : K :=
    (u 1*v 2+u 2*v 1)*w 3 + (u 1*v 5+u 5*v 1+u 2*v 4+u 4*v 2)*w 0 +
    (u 2*v 0+u 0*v 2)*w 4 + (u 2*v 3+u 3*v 2+u 0*v 5+u 5*v 0)*w 1 +
    (u 0*v 1+u 1*v 0)*w 5 + (u 0*v 4+u 4*v 0+u 1*v 3+u 3*v 1)*w 2
def Orth (u v : S) := ∀ w, W u v w = 0
def Pure (u : S) := u 0=0 ∧ u 1=0 ∧ u 2=0
def Supp (i : Fin 3) (u : S) := ∀ k : I, k ≠ X i → k ≠ Y i → u k = 0
def Rail (i : Fin 3) (u : S) := u (X i) ≠ 0 ∧ Supp i u
lemma ws (u v w : S) : W u v w = W v u w := by unfold W; ring
lemma wf (u v w : S) : W u v w = W u w v := by unfold W; ring
lemma wl (u v w x : S) (s t : K) :
    W (lc s u t v) w x = s*W u w x + t*W v w x := by simp only [W,lc_at]; ring
lemma wm (u v w x : S) (s t : K) :
    W w (lc s u t v) x = s*W w u x + t*W w v x := by rw [ws,wl,ws u,ws v]
lemma Orth.symm {u v : S} (h : Orth u v) : Orth v u := by intro x; rw [ws,h x]
lemma pureOrth {u v : S} (h : Pure u) (k : Pure v) : Orth u v := by
  obtain ⟨a,b,c⟩ := h
  obtain ⟨d,e,f⟩ := k
  intro x; simp [W,a,b,c,d,e,f]
def wc (u v : S) : S →ₗ[K] K where
  toFun x := W u v x
  map_add' := by intros; simp only [W,Pi.add_apply]; ring
  map_smul' := by intros; simp only [W,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

@[simp] lemma vec5 (a b c d e f : K) : ![a,b,c,d,e,f] (5 : Fin 6) = f := rfl

lemma nondeg (u : S) (h : ∀ v w, W u v w = 0) : u=0 := by
  funext i
  fin_cases i
  · simpa [W] using h ![0,1,0,0,0,0] ![0,0,0,0,0,1]
  · simpa [W] using h ![0,0,1,0,0,0] ![0,0,0,1,0,0]
  · simpa [W] using h ![1,0,0,0,0,0] ![0,0,0,0,1,0]
  · simpa [W] using h ![0,1,0,0,0,0] ![0,0,1,0,0,0]
  · simpa [W] using h ![0,0,1,0,0,0] ![1,0,0,0,0,0]
  · simpa [W] using h ![1,0,0,0,0,0] ![0,1,0,0,0,0]

lemma supp_lc {u p : S} {i : Fin 3} (a : Supp i u) (b : Supp i p) (s t : K) :
    Supp i (lc s u t p) := by
  intro k h g; simp [a k h g,b k h g]
lemma planeSpan {u p v : S} {i : Fin 3} (a : Supp i u) (b : Supp i p) (c : Supp i v)
    (k : Ind u p) : ∃ s t, lc s u t p = v := by
  have hd : det (u (X i)) (u (Y i)) (p (X i)) (p (Y i)) ≠ 0 := by
    apply det_of_ker
    intro s t e f
    apply k
    funext j
    by_cases h : j = X i
    · subst j; exact e
    by_cases g : j = Y i
    · subst j; exact f
    exact supp_lc a b s t j h g
  let m := det (u (X i)) (u (Y i)) (p (X i)) (p (Y i))
  let s := (v (X i)*p (Y i)-v (Y i)*p (X i))/m
  let t := (u (X i)*v (Y i)-u (Y i)*v (X i))/m
  refine ⟨s,t,?_⟩
  funext j
  have hm : m ≠ 0 := hd
  by_cases h : j = X i
  · subst j; simp only [lc_at,s,t]; field_simp; simp only [m,det]; ring
  by_cases g : j = Y i
  · subst j; simp only [lc_at,s,t]; field_simp; simp only [m,det]; ring
  rw [supp_lc a b s t j h g, c j h g]

lemma rad0 {u v : S} (a : Rail 0 u) (h : Orth u v) : Supp 0 v := by
  have hn : u 0 ≠ 0 := a.1
  have u1 : u 1 = 0 := a.2 1 (by decide) (by decide)
  have u2 : u 2 = 0 := a.2 2 (by decide) (by decide)
  have u4 : u 4 = 0 := a.2 4 (by decide) (by decide)
  have u5 : u 5 = 0 := a.2 5 (by decide) (by decide)
  have v1 : v 1 = 0 := by
    apply (mul_eq_zero.mp (show u 0*v 1 = 0 from ?_)).resolve_left hn
    simpa [W,u1,u2,u4,u5] using h ![0,0,0,0,0,1]
  have v2 : v 2 = 0 := by
    apply (mul_eq_zero.mp (show u 0*v 2 = 0 from ?_)).resolve_left hn
    simpa [W,u1,u2,u4,u5] using h ![0,0,0,0,1,0]
  have v4 : v 4 = 0 := by
    apply (mul_eq_zero.mp (show u 0*v 4 = 0 from ?_)).resolve_left hn
    simpa [W,u1,u2,u4,u5,v1] using h ![0,0,1,0,0,0]
  have v5 : v 5 = 0 := by
    apply (mul_eq_zero.mp (show u 0*v 5 = 0 from ?_)).resolve_left hn
    simpa [W,u1,u2,u4,u5,v2] using h ![0,1,0,0,0,0]
  intro m h1 h2
  fin_cases m
  · exact (h1 rfl).elim
  · exact v1
  · exact v2
  · exact (h2 rfl).elim
  · exact v4
  · exact v5
lemma in0 {u : S} (hn : u 0 ≠ 0) (h : Orth u u) : Rail 0 u := by
  have u1 : u 1 = 0 := by
    apply (mul_eq_zero.mp (show u 0*u 1 = 0 from ?_)).resolve_left hn
    have a := h ![0,0,0,0,0,1]
    simp [W,-mul_eq_zero] at a
    linear_combination a/2
  have u2 : u 2 = 0 := by
    apply (mul_eq_zero.mp (show u 0*u 2 = 0 from ?_)).resolve_left hn
    have a := h ![0,0,0,0,1,0]
    simp [W,-mul_eq_zero] at a
    linear_combination a/2
  have u4 : u 4 = 0 := by
    apply (mul_eq_zero.mp (show u 0*u 4 = 0 from ?_)).resolve_left hn
    have a := h ![0,0,1,0,0,0]
    simp [W,u1] at a
    linear_combination a/2
  have u5 : u 5 = 0 := by
    apply (mul_eq_zero.mp (show u 0*u 5 = 0 from ?_)).resolve_left hn
    have a := h ![0,1,0,0,0,0]
    simp [W,u2] at a
    linear_combination a/2
  refine ⟨hn,?_⟩
  intro m h1 h2
  fin_cases m
  · exact (h1 rfl).elim
  · exact u1
  · exact u2
  · exact (h2 rfl).elim
  · exact u4
  · exact u5

lemma rad1 {u v : S} (a : Rail 1 u) (h : Orth u v) : Supp 1 v := by
  have hn : u 1 ≠ 0 := a.1
  have u2 : u 2 = 0 := a.2 2 (by decide) (by decide)
  have u0 : u 0 = 0 := a.2 0 (by decide) (by decide)
  have u5 : u 5 = 0 := a.2 5 (by decide) (by decide)
  have u3 : u 3 = 0 := a.2 3 (by decide) (by decide)
  have v2 : v 2 = 0 := by
    apply (mul_eq_zero.mp (show u 1*v 2 = 0 from ?_)).resolve_left hn
    simpa [W,u2,u0,u5,u3] using h ![0,0,0,1,0,0]
  have v0 : v 0 = 0 := by
    apply (mul_eq_zero.mp (show u 1*v 0 = 0 from ?_)).resolve_left hn
    simpa [W,u2,u0,u5,u3] using h ![0,0,0,0,0,1]
  have v5 : v 5 = 0 := by
    apply (mul_eq_zero.mp (show u 1*v 5 = 0 from ?_)).resolve_left hn
    simpa [W,u2,u0,u5,u3,v2] using h ![1,0,0,0,0,0]
  have v3 : v 3 = 0 := by
    apply (mul_eq_zero.mp (show u 1*v 3 = 0 from ?_)).resolve_left hn
    simpa [W,u2,u0,u5,u3,v0] using h ![0,0,1,0,0,0]
  intro m h1 h2
  fin_cases m
  · exact v0
  · exact (h1 rfl).elim
  · exact v2
  · exact v3
  · exact (h2 rfl).elim
  · exact v5
lemma in1 {u : S} (hn : u 1 ≠ 0) (h : Orth u u) : Rail 1 u := by
  have u2 : u 2 = 0 := by
    apply (mul_eq_zero.mp (show u 1*u 2 = 0 from ?_)).resolve_left hn
    have a := h ![0,0,0,1,0,0]
    simp [W,-mul_eq_zero] at a
    linear_combination a/2
  have u0 : u 0 = 0 := by
    apply (mul_eq_zero.mp (show u 1*u 0 = 0 from ?_)).resolve_left hn
    have a := h ![0,0,0,0,0,1]
    simp [W,-mul_eq_zero] at a
    linear_combination a/2
  have u5 : u 5 = 0 := by
    apply (mul_eq_zero.mp (show u 1*u 5 = 0 from ?_)).resolve_left hn
    have a := h ![1,0,0,0,0,0]
    simp [W,u2] at a
    linear_combination a/2
  have u3 : u 3 = 0 := by
    apply (mul_eq_zero.mp (show u 1*u 3 = 0 from ?_)).resolve_left hn
    have a := h ![0,0,1,0,0,0]
    simp [W,u0] at a
    linear_combination a/2
  refine ⟨hn,?_⟩
  intro m h1 h2
  fin_cases m
  · exact u0
  · exact (h1 rfl).elim
  · exact u2
  · exact u3
  · exact (h2 rfl).elim
  · exact u5

lemma rad2 {u v : S} (a : Rail 2 u) (h : Orth u v) : Supp 2 v := by
  have hn : u 2 ≠ 0 := a.1
  have u0 : u 0 = 0 := a.2 0 (by decide) (by decide)
  have u1 : u 1 = 0 := a.2 1 (by decide) (by decide)
  have u3 : u 3 = 0 := a.2 3 (by decide) (by decide)
  have u4 : u 4 = 0 := a.2 4 (by decide) (by decide)
  have v0 : v 0 = 0 := by
    apply (mul_eq_zero.mp (show u 2*v 0 = 0 from ?_)).resolve_left hn
    simpa [W,u0,u1,u3,u4] using h ![0,0,0,0,1,0]
  have v1 : v 1 = 0 := by
    apply (mul_eq_zero.mp (show u 2*v 1 = 0 from ?_)).resolve_left hn
    simpa [W,u0,u1,u3,u4] using h ![0,0,0,1,0,0]
  have v3 : v 3 = 0 := by
    apply (mul_eq_zero.mp (show u 2*v 3 = 0 from ?_)).resolve_left hn
    simpa [W,u0,u1,u3,u4,v0] using h ![0,1,0,0,0,0]
  have v4 : v 4 = 0 := by
    apply (mul_eq_zero.mp (show u 2*v 4 = 0 from ?_)).resolve_left hn
    simpa [W,u0,u1,u3,u4,v1] using h ![1,0,0,0,0,0]
  intro m h1 h2
  fin_cases m
  · exact v0
  · exact v1
  · exact (h1 rfl).elim
  · exact v3
  · exact v4
  · exact (h2 rfl).elim
lemma in2 {u : S} (hn : u 2 ≠ 0) (h : Orth u u) : Rail 2 u := by
  have u0 : u 0 = 0 := by
    apply (mul_eq_zero.mp (show u 2*u 0 = 0 from ?_)).resolve_left hn
    have a := h ![0,0,0,0,1,0]
    simp [W,-mul_eq_zero] at a
    linear_combination a/2
  have u1 : u 1 = 0 := by
    apply (mul_eq_zero.mp (show u 2*u 1 = 0 from ?_)).resolve_left hn
    have a := h ![0,0,0,1,0,0]
    simp [W,-mul_eq_zero] at a
    linear_combination a/2
  have u3 : u 3 = 0 := by
    apply (mul_eq_zero.mp (show u 2*u 3 = 0 from ?_)).resolve_left hn
    have a := h ![0,1,0,0,0,0]
    simp [W,u0] at a
    linear_combination a/2
  have u4 : u 4 = 0 := by
    apply (mul_eq_zero.mp (show u 2*u 4 = 0 from ?_)).resolve_left hn
    have a := h ![1,0,0,0,0,0]
    simp [W,u1] at a
    linear_combination a/2
  refine ⟨hn,?_⟩
  intro m h1 h2
  fin_cases m
  · exact u0
  · exact u1
  · exact (h1 rfl).elim
  · exact u3
  · exact u4
  · exact (h2 rfl).elim
lemma rad {u v : S} {i : Fin 3} (a : Rail i u) (h : Orth u v) : Supp i v := by
  fin_cases i
  · exact rad0 a h
  · exact rad1 a h
  · exact rad2 a h
lemma suppOrth {u v : S} {i : Fin 3} (a : Supp i u) (b : Supp i v) : Orth u v := by
  intro x
  fin_cases i
  · simp [W,a 1 (by decide) (by decide),a 2 (by decide) (by decide),a 4 (by decide) (by decide),a 5 (by decide) (by decide),b 1 (by decide) (by decide),b 2 (by decide) (by decide),b 4 (by decide) (by decide),b 5 (by decide) (by decide)]
  · simp [W,a 0 (by decide) (by decide),a 2 (by decide) (by decide),a 3 (by decide) (by decide),a 5 (by decide) (by decide),b 0 (by decide) (by decide),b 2 (by decide) (by decide),b 3 (by decide) (by decide),b 5 (by decide) (by decide)]
  · simp [W,a 0 (by decide) (by decide),a 1 (by decide) (by decide),a 3 (by decide) (by decide),a 4 (by decide) (by decide),b 0 (by decide) (by decide),b 1 (by decide) (by decide),b 3 (by decide) (by decide),b 4 (by decide) (by decide)]
lemma railAt {u : S} (h : Orth u u) (i : Fin 3) (hi : u (X i) ≠ 0) : Rail i u := by
  fin_cases i
  · exact in0 hi h
  · exact in1 hi h
  · exact in2 hi h
end WMin
