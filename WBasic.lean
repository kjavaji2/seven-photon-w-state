/- Permanent, elementary two-by-two tests and the coordinate plane lemma. -/
import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace WMin
abbrev K := ℂ
abbrev E := Fin 3 → K
abbrev S := Fin 6 → K
def T (x y z : E) : K :=
 (x 1*y 2+x 2*y 1)*z 0 + (x 2*y 0+x 0*y 2)*z 1 + (x 0*y 1+x 1*y 0)*z 2

def lc {n : ℕ} (s : K) (x : Fin n → K) (t : K) (y : Fin n → K) := s • x + t • y
@[simp] lemma lc_at {n : ℕ} (s t : K) (x y : Fin n → K) (i : Fin n) :
    lc s x t y i = s*x i+t*y i := rfl

def Ind {n : ℕ} (x y : Fin n → K) := ∀ s t : K, lc s x t y = 0 → s = 0 ∧ t = 0
lemma Ind.left {n : ℕ} {x y : Fin n → K} (h : Ind x y) : x ≠ 0 := by
  intro hx
  exact one_ne_zero (h 1 0 (by simp [lc,hx])).1
lemma Ind.right {n : ℕ} {x y : Fin n → K} (h : Ind x y) : y ≠ 0 := by
  intro hy
  exact one_ne_zero (h 0 1 (by simp [lc,hy])).2

lemma tc (a b c : E) : T a b c = T b c a := by unfold T; ring
lemma ts (a b c : E) : T a b c = T b a c := by unfold T; ring
lemma tf (a b c : E) : T a b c = T a c b := by unfold T; ring
lemma tl (a b c d : E) (s t : K) : T (lc s a t b) c d = s*T a c d+t*T b c d := by
  simp only [T, lc_at]; ring
lemma tm (a b c d : E) (s t : K) : T c (lc s a t b) d = s*T c a d+t*T c b d := by
  rw [ts,tl,ts a, ts b]
lemma tr (a b c d : E) (s t : K) : T c d (lc s a t b) = s*T c d a+t*T c d b := by
  rw [tf,tm,tf c a,tf c b]

def det (x y z t : K) := x*t-y*z
lemma detker {a b c d : K} (h : det a b c d ≠ 0) {s t : K}
    (h1 : s*a+t*c = 0) (h2 : s*b+t*d = 0) : s=0 ∧ t=0 := by
  constructor
  · apply (mul_eq_zero.mp (show s * det a b c d = 0 from by
      unfold det; linear_combination d*h1-c*h2)).resolve_right h
  · apply (mul_eq_zero.mp (show t * det a b c d = 0 from by
      unfold det; linear_combination a*h2-b*h1)).resolve_right h

lemma det_of_ker {a b c d : K} (h : ∀ s t : K, s*a+t*c=0 → s*b+t*d=0 → s=0 ∧ t=0) :
    det a b c d ≠ 0 := by
  intro e
  unfold det at e
  obtain ⟨_,ha⟩ := h c (-a) (by ring) (by linear_combination -e)
  obtain ⟨_,hb⟩ := h d (-b) (by linear_combination e) (by ring)
  exact one_ne_zero (h 1 0 (by simp [neg_eq_zero.mp ha]) (by simp [neg_eq_zero.mp hb])).1

def boxD (u v w z r : E) := det (T u v z) (T u v r) (T u w z) (T u w r)
lemma box_left {u v w z r : E} (h : boxD u v w z r ≠ 0) : Ind v w := by
  intro s t e
  apply detker h
  · rw [← tm,e]; simp [T]
  · rw [← tm,e]; simp [T]
lemma box_right {u v w z r : E} (h : boxD u v w z r ≠ 0) : Ind z r := by
  apply box_left (u:=u) (z:=v) (r:=w)
  unfold boxD det at *
  rwa [tf u z v,tf u z w,tf u r v,tf u r w,mul_comm (T u w z)]

def rot (x : E) : E := ![x 1,x 2,x 0]
lemma tRot (a b c : E) : T (rot a) (rot b) (rot c) = T a b c := by
  simp [T,rot]; ring
lemma rot3 (a : E) : rot (rot (rot a)) = a := by ext i; fin_cases i <;> rfl
lemma indRot {x y : E} (h : Ind x y) : Ind (rot x) (rot y) := by
  intro s t e
  apply h
  funext i
  fin_cases i
  · exact congrFun e 2
  · exact congrFun e 0
  · exact congrFun e 1

def Plane (z r : E) := z 2 = 0 ∧ r 2 = 0 ∧ det (z 0) (z 1) (r 0) (r 1) ≠ 0
lemma plane_of {z r : E} (h : ∀ x, T z r x = 0)
    (hd : det (z 0) (z 1) (r 0) (r 1) ≠ 0) : Plane z r := by
  have a := h ![1,0,0]
  have b := h ![0,1,0]
  simp [T] at a b
  obtain ⟨hr,hz⟩ := detker hd (s:=r 2) (t:=z 2)
    (by linear_combination b) (by linear_combination a)
  exact ⟨hz,hr,hd⟩

lemma planes {z r : E} (hi : Ind z r) (h : ∀ x, T z r x = 0) :
    Plane z r ∨ Plane (rot z) (rot r) ∨ Plane (rot (rot z)) (rot (rot r)) := by
  have hr : ∀ x, T (rot z) (rot r) x = 0 := fun x => by
    rw [← rot3 x, tRot, h]
  have hs : ∀ x, T (rot (rot z)) (rot (rot r)) x = 0 := fun x => by
    rw [← rot3 x, tRot, hr]
  by_cases d : det (z 0) (z 1) (r 0) (r 1) ≠ 0
  · exact .inl (plane_of h d)
  by_cases e : det (z 1) (z 2) (r 1) (r 2) ≠ 0
  · exact .inr (.inl (plane_of hr e))
  by_cases f : det (z 2) (z 0) (r 2) (r 0) ≠ 0
  · exact .inr (.inr (plane_of hs f))
  simp only [not_not,det] at d e f
  exfalso
  apply hi.left
  funext i
  apply neg_eq_zero.mp
  apply (hi (r i) (-(z i)) _).2
  funext j
  simp only [lc_at,Pi.zero_apply]
  fin_cases i <;> fin_cases j
  · ring
  · linear_combination (norm := ring1!) -d
  · linear_combination (norm := ring1!) f
  · linear_combination (norm := ring1!) d
  · ring
  · linear_combination (norm := ring1!) -e
  · linear_combination (norm := ring1!) -f
  · linear_combination (norm := ring1!) e
  · ring

lemma cut {z r a b : E} (p : Plane z r) (h : T a b z = 0) (k : T a b r = 0) :
    a 1*b 2+a 2*b 1=0 ∧ a 2*b 0+a 0*b 2=0 := by
  obtain ⟨p1,p2,p3⟩ := p
  simp only [T,p1,p2,mul_zero,add_zero] at h k
  apply detker (a:=z 0) (b:=r 0) (c:=z 1) (d:=r 1) _ h k
  unfold det at *
  rwa [mul_comm (r 0)]
end WMin
