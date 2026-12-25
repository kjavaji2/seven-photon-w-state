/- Coefficient formula over the complex field and the universal lower bound. -/
import WCases

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace WMin

/-- Ordered coefficients of the polar form of the post-heralding cubic. -/
abbrev Array3 (n : ℕ) := Fin n → Fin n → Fin n → K

def form {n : ℕ} (C : Array3 n) (x y z : Fin n → K) :=
  ∑ i, ∑ j, ∑ k, x i * (y j * (z k * C i j k))

def unitVec {n : ℕ} (i : Fin n) : Fin n → K := Pi.single i 1

lemma form_unit {n : ℕ} (C : Array3 n) (i j : Fin n) (z : Fin n → K) :
    form C (unitVec i) (unitVec j) z = ∑ k, z k*C i j k := by
  simp [form,unitVec,Pi.single_apply,ite_mul,Finset.sum_ite_irrel]

lemma form_three {n : ℕ} (C : Array3 n) (i j k : Fin n) :
    form C (unitVec i) (unitVec j) (unitVec k) = C i j k := by
  rw [form_unit]; simp [unitVec,Pi.single_apply,ite_mul]

/-- Exact after scaling the unnormalised branch by a nonzero scalar.
The inputs to the polar forms are arbitrary complex signal directions. -/
def Exact {n : ℕ} (M : S →ₗ[K] (Fin n → K)) (C : Array3 n) (a : K) :=
  ∀ x y z : S, form C (M x) (M y) (M z) = a * W x y z

section Rank
variable {n : ℕ} {M : S →ₗ[K] (Fin n → K)} {C : Array3 n} {a : K}
lemma Exact.inj (h : Exact M C a) (ha : a ≠ 0) : Function.Injective M := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  apply nondeg
  intro y z
  apply (mul_eq_zero.mp (show a * W x y z = 0 from ?_)).resolve_left ha
  rw [← h, hx]
  simp [form]

theorem six_le (h : Exact M C a) (ha : a ≠ 0) : 6 ≤ n := by
  have r := LinearMap.finrank_le_finrank_of_injective (f:=M) (h.inj ha)
  simpa [S,FiniteDimensional.finrank_pi] using r

end Rank
variable {a : K}
noncomputable def Scaled (a : K) (x : E) : E := ![x 0/a,x 1,x 2]
lemma scaleT (x y z : E) (ha : a ≠ 0) : T (Scaled a x) (Scaled a y) (Scaled a z) = T x y z / a := by
  simp [T,Scaled]; field_simp

/-- Three detector slots. Columns may be arbitrary and rows may repeat.
Vacuum output slots have already been set to zero. -/
def Complement (D : I → E) (C : Array3 6) :=
  ∀ i j k l m t : I, [i,j,k,l,m,t].Nodup → C i j k = T (D l) (D m) (D t)

lemma sixImpossible {L : S →ₗ[K] S} {B : Array3 6} {D : I → E}
    (h : Exact L B a) (ha : a ≠ 0) (diag : ∀ i k, B i i k = 0)
    (comp : Complement D B) : False := by
  let e : S ≃ₗ[K] S := LinearEquiv.ofBijective L ⟨h.inj ha,LinearMap.surjective_of_injective (h.inj ha)⟩
  let P : I → S := fun i => e.symm (unitVec i)
  have hP (i : I) : L (P i) = unitVec i := e.apply_symm_apply _
  apply noFrame (P:=P) (D:=fun j => Scaled a (D j))
  constructor
  · intro i
    refine ⟨(LinearMap.proj (R:=K) (φ:=fun _ : I => K) i).comp L,?_⟩
    intro j
    change L (P j) i = _
    rw [hP,unitVec,Pi.single_apply]
  · intro f hf x
    have eq : (∑ i, L x i • P i) = x := by
      apply h.inj ha
      rw [map_sum]
      funext j
      simp [Finset.sum_apply,map_smul,hP,unitVec,Pi.single_apply,smul_eq_mul,mul_ite]
    rw [← eq,map_sum]
    simp [map_smul,hf]
  · intro i x
    apply (mul_eq_zero.mp (show a*W (P i) (P i) x=0 from ?_)).resolve_left ha
    rw [← h,hP,form_unit]
    simp [diag]
  · intro i j k l m t nd
    have eq := h (P i) (P j) (P k)
    rw [hP,hP,hP,form_three,comp _ _ _ _ _ _ nd] at eq
    rw [scaleT _ _ _ ha,eq]
    field_simp

/-- Laplace expansion of a permanent, using detector rows 0 through m−1.
A mode counted several times is listed once per detected photon. -/
def per {m : ℕ} (R : ℕ → Fin m → K) : ℕ → Finset (Fin m) → K
  | 0, A => if A = ∅ then 1 else 0
  | t+1, A => ∑ j in A, R t j * per R t (A.erase j)

/-- Coefficients are indexed by the three surviving input labels.
The ordered sum evaluates the polar form, not the diagonal cubic. -/
def coeff {m : ℕ} (R : ℕ → Fin m → K) : Array3 m :=
  fun i j k => if [i,j,k].Nodup then
    per R (m-3) (Finset.univ \ {i,j,k}) else 0

lemma per_three (R : ℕ → I → K) (l m t : I) (lm : l ≠ m) (lt : l ≠ t) (mt : m ≠ t) :
    per R 3 {l,m,t} = T ![R 0 l,R 1 l,R 2 l] ![R 0 m,R 1 m,R 2 m] ![R 0 t,R 1 t,R 2 t] := by
  simp [per,T,lm,lt,mt,Ne.symm lm,Ne.symm lt,Ne.symm mt,Finset.erase_insert_eq_erase,
    Finset.erase_insert,Finset.erase_insert_of_ne,Nat.reduceSub]
  ring

lemma complementary (R : ℕ → I → K) :
    Complement (fun i => ![R 0 i,R 1 i,R 2 i]) (coeff R) := by
  intro i j k l m t h
  have all := cover h
  have single := h
  simp at single
  rcases single with ⟨⟨hij,hik,hil,him,hit⟩,⟨hjk,hjl,hjm,hjt⟩,⟨hkl,hkm,hkt⟩,⟨hlm,hlt⟩,hmt⟩
  have hji := Ne.symm hij
  have hki := Ne.symm hik
  have hli := Ne.symm hil
  have hmi := Ne.symm him
  have hti := Ne.symm hit
  have hkj := Ne.symm hjk
  have hlj := Ne.symm hjl
  have hmj := Ne.symm hjm
  have htj := Ne.symm hjt
  have hlk := Ne.symm hkl
  have hmk := Ne.symm hkm
  have htk := Ne.symm hkt
  have hml := Ne.symm hlm
  have htl := Ne.symm hlt
  have htm := Ne.symm hmt

  have g : (Finset.univ \ {i,j,k} : Finset I) = {l,m,t} := by
    ext x
    rcases all x with e|e|e|e|e|e <;> subst x <;> simp [*]
  rw [coeff, if_pos (by simp [*]),g]
  exact per_three R l m t hlm hlt hmt

/-- Every exact nonzero polar identity for a product input and specified
detector slots requires at least seven input factors, over the complex field. -/
theorem seven_le {n : ℕ} {M : S →ₗ[K] (Fin n → K)} (R : ℕ → Fin n → K) (ha : a ≠ 0) (h : Exact M (coeff R) a) : 7 ≤ n := by
  rcases Nat.eq_or_lt_of_le (six_le h ha) with e|e
  · subst n
    exact (sixImpossible h ha (by intros; simp [coeff]) (complementary R)).elim
  · exact e

#check seven_le
#print axioms seven_le
end WMin
