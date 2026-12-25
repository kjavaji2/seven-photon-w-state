/- Three x-bearing directions. Exclusion using kernels of the cross forms. -/
import WDouble

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace WMin

def Full (a b c : E) := ∀ q, combo a b c q = 0 → q = 0
variable {a b c d e f : E}
lemma Full.ind (h : Full a b c) : Ind a b := by
  intro s t hst
  have k := h ![s,t,0] (by simp [combo,hst])
  exact ⟨congrFun k 0,congrFun k 1⟩
lemma Full.cyc (h : Full a b c) : Full b c a := by
  intro q hq
  have k := h ![q 2,q 0,q 1] (by
    rw [← hq]; funext i; simp [combo,smul_eq_mul]; ring)
  funext i; fin_cases i
  · exact congrFun k 1
  · exact congrFun k 2
  · exact congrFun k 0
lemma Full.turn (h : Full a b c) : Full (rot a) (rot b) (rot c) := by
  intro q hq
  apply h
  funext i; fin_cases i
  · exact congrFun hq 2
  · exact congrFun hq 0
  · exact congrFun hq 1

lemma excludePlane (p : Plane a b) (h : Full a b c) (k : Ind d e)
    (ad : T c d a = 0) (bd : T c d b = 0) (ae : T c e a = 0) (be : T c e b = 0) : False := by
  have hc : c 2 ≠ 0 := by
    obtain ⟨q,eq⟩ := span3 h ![0,0,1]
    intro h0
    have j := congrFun eq 2
    simp [combo,p.1,p.2.1,h0] at j
  obtain ⟨d1,d0⟩ := cut p ad bd
  obtain ⟨e1,e0⟩ := cut p ae be
  have g : lc (e 2) d (-(d 2)) e = 0 := by
    funext i
    apply mul_left_cancel₀ hc
    simp only [lc_at,Pi.zero_apply,mul_zero]
    fin_cases i
    · linear_combination (norm := ring1!) e 2*d0-d 2*e0
    · linear_combination (norm := ring1!) e 2*d1-d 2*e1
    · ring
  have he := (k _ _ g).1
  apply k.right
  have he0 : e 0 = 0 := (mul_eq_zero.mp (by simpa [he] using e0 : c 2 * e 0 = 0)).resolve_left hc
  have he1 : e 1 = 0 := (mul_eq_zero.mp (by simpa [he] using e1 : c 2 * e 1 = 0)).resolve_left hc
  funext i; fin_cases i
  · exact he0
  · exact he1
  · exact he

lemma cross (h : Full a b c) (k : Ind d e)
    (ad : T c d a = 0) (bd : T c d b = 0) (ae : T c e a = 0) (be : T c e b = 0) :
    ¬∀ x, T a b x = 0 := by
  intro zero
  rcases planes h.ind zero with p|p|p
  · exact excludePlane p h k ad bd ae be
  · apply excludePlane p h.turn (indRot k) <;> simp only [tRot,ad,bd,ae,be]
  · apply excludePlane p h.turn.turn (indRot (indRot k)) <;> simp only [tRot,ad,bd,ae,be]

def evaluate (d e f : E) : E →ₗ[K] E where
  toFun x := ![T e f x, T f d x, T d e x]
  map_add' := by intros; funext i; fin_cases i <;> simp [T] <;> ring
  map_smul' := by intros; funext i; fin_cases i <;> simp [T,smul_eq_mul] <;> ring

lemma ontoInd (h : Function.Surjective (evaluate d e f)) : Ind d e := by
  intro s t eq
  obtain ⟨x,hx⟩ := h ![1,0,0]
  obtain ⟨y,hy⟩ := h ![0,1,0]
  have e1 : T e f x = 1 := congrFun hx 0
  have e2 : T f d x = 0 := congrFun hx 1
  have e3 : T e f y = 0 := congrFun hy 0
  have e4 : T f d y = 1 := congrFun hy 1
  have g (z : E) : s*T d f z + t*T e f z = 0 := by rw [← tl,eq]; simp [T]
  exact ⟨by simpa [ts d f,e3,e4] using g y,by simpa [ts d f,e1,e2] using g x⟩

theorem noSingle (h : Full a b c) (k : Ind d e)
    (abc : T a b c = 0)
    (abd : T a b d = 0) (abe : T a b e = 0)
    (bcd : T b c d = 0) (bce : T b c e = 0)
    (cad : T c a d = 0) (cae : T c a e = 0) : False := by
  have ab := cross h k (by rw [tf,cad]) (by rw [tc,tc,bcd]) (by rw [tf,cae]) (by rw [tc,tc,bce])
  have bc := cross h.cyc k (by rw [tf,abd]) (by rw [tc,tc,cad]) (by rw [tf,abe]) (by rw [tc,tc,cae])
  have ca := cross h.cyc.cyc k (by rw [tf,bcd]) (by rw [tc,tc,abd]) (by rw [tf,bce]) (by rw [tc,tc,abe])
  obtain ⟨s,t,ha⟩ := inPlane k bc bcd bce (by rw [tc,tc,abc])
  obtain ⟨p,q,hb⟩ := inPlane k ca cad cae (by rw [tc,abc])
  have aa : T a b a = 0 := by
    calc
      _ = T a b (lc s d t e) := by rw [ha]
      _ = 0 := by rw [tr,abd,abe]; ring
  have bb : T a b b = 0 := by
    calc
      _ = T a b (lc p d q e) := by rw [hb]
      _ = 0 := by rw [tr,abd,abe]; ring
  apply ab
  intro x
  obtain ⟨q,rfl⟩ := span3 h x
  simp [tcombo,aa,bb,abc]
end WMin
