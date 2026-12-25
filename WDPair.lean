/- Derive regularity and separation of the mixed slices directly from the W polar form. -/
import WFrame

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace WMin

variable {P : I → S} {D : I → E} {u p v w z r : I} {i : Fin 3}

lemma Frame.regular (h : Frame P D) (hn : [u,p,v,w,z,r].Nodup)
    (hu : Rail i (P u)) (hp : Rail i (P p)) (hv : Orth (P v) (P w))
    (s t : K) (hne : s*P p (X i)+t*P u (X i) ≠ 0) :
    boxD (lc s (D u) t (D p)) (D v) (D w) (D z) (D r) ≠ 0 := by
  have single := hn
  simp at single
  rcases single with ⟨⟨hup,huv,huw,huz,hur⟩,⟨hpv,hpw,hpz,hpr⟩,⟨hvw,hvz,hvr⟩,⟨hwz,hwr⟩,hzr⟩
  have hpu := Ne.symm hup
  have hvu := Ne.symm huv
  have hwu := Ne.symm huw
  have hzu := Ne.symm huz
  have hru := Ne.symm hur
  have hvp := Ne.symm hpv
  have hwp := Ne.symm hpw
  have hzp := Ne.symm hpz
  have hrp := Ne.symm hpr
  have hwv := Ne.symm hvw
  have hzv := Ne.symm hvz
  have hrv := Ne.symm hvr
  have hzw := Ne.symm hwz
  have hrw := Ne.symm hwr
  have hrz := Ne.symm hzr

  let H := lc s (P p) t (P u)
  have hr : Rail i H := ⟨hne,supp_lc hp.2 hu.2 s t⟩
  have L (a b c d : I) (m : [p,a,b,u,c,d].Nodup) (n : [u,a,b,p,c,d].Nodup) :
      T (lc s (D u) t (D p)) (D c) (D d) = W H (P a) (P b) := by
    rw [tl,← h.matchT _ _ _ _ _ _ m,← h.matchT _ _ _ _ _ _ n]; exact (wl _ _ _ _ _ _).symm
  unfold boxD
  rw [L w r v z (by simp [*]) (by simp [*]), L w z v r (by simp [*]) (by simp [*]),
      L v r w z (by simp [*]) (by simp [*]), L v z w r (by simp [*]) (by simp [*])]
  apply det_of_ker
  intro l m er ez
  let Q := lc l (P w) m (P v)
  have hq : Orth H Q := by
    apply h.orth
    intro j
    rcases cover hn j with ej|ej|ej|ej|ej|ej <;> subst j
    · rw [wf]; exact suppOrth hr.2 hu.2 Q
    · rw [wf]; exact suppOrth hr.2 hp.2 Q
    · rw [wf,ws,wf]
      dsimp only [Q]; rw [wm,hv H,h.self v H]; ring
    · rw [wf,ws,wf]
      dsimp only [Q]; rw [wm,h.self w H,hv.symm H]; ring
    · dsimp only [Q]; rw [wm]; exact ez
    · dsimp only [Q]; rw [wm]; exact er
  obtain ⟨o,k,e⟩ := planeSpan hu.2 hp.2 (rad hr hq) (h.ind hup)
  exact h.disjoint hwu hwp hvu hvp hwv e.symm

lemma Frame.doubleImpossible (h : Frame P D) (hn : [u,p,v,w,z,r].Nodup)
    (hu : Rail i (P u)) (hp : Rail i (P p)) (hv : Orth (P v) (P w)) : False := by
  have single := hn
  simp at single
  rcases single with ⟨⟨hup,huv,huw,huz,hur⟩,⟨hpv,hpw,hpz,hpr⟩,⟨hvw,hvz,hvr⟩,⟨hwz,hwr⟩,hzr⟩
  have hpu := Ne.symm hup
  have hvu := Ne.symm huv
  have hwu := Ne.symm huw
  have hzu := Ne.symm huz
  have hru := Ne.symm hur
  have hvp := Ne.symm hpv
  have hwp := Ne.symm hpw
  have hzp := Ne.symm hpz
  have hrp := Ne.symm hpr
  have hwv := Ne.symm hvw
  have hzv := Ne.symm hvz
  have hrv := Ne.symm hvr
  have hzw := Ne.symm hwz
  have hrw := Ne.symm hwr
  have hrz := Ne.symm hzr

  have up := suppOrth hu.2 hp.2
  apply noDouble (u:=D u) (p:=D p) (v:=D v) (w:=D w) (z:=D z) (r:=D r)
    (A:=P p (X i)) (B:=P u (X i))
  refine ⟨hp.1,hu.1,?_,?_,?_,?_,?_,?_,?_,?_,h.regular hn hu hp hv,?_⟩
  · rw [← h.matchT v w r u p z (by simp [*])]; exact hv _
  · rw [← h.matchT v w z u p r (by simp [*])]; exact hv _
  · rw [← h.matchT u p r v w z (by simp [*])]; exact up _
  · rw [← h.matchT u p z v w r (by simp [*])]; exact up _
  · rw [← h.matchT v w p z r u (by simp [*])]; exact hv _
  · rw [← h.matchT v w u z r p (by simp [*])]; exact hv _
  · rw [← h.matchT u p w z r v (by simp [*])]; exact up _
  · rw [← h.matchT u p v z r w (by simp [*])]; exact up _
  intro s t gvw gzr gvz gvr gwz gwr
  let H := lc s (P p) t (P u)
  have hr := supp_lc hp.2 hu.2 s t
  have L (a b c d : I) (m : [p,a,b,u,c,d].Nodup) (n : [u,a,b,p,c,d].Nodup)
      (e : T (lc s (D u) t (D p)) (D c) (D d) = 0) : W H (P a) (P b) = 0 := by
    rw [tl,← h.matchT _ _ _ _ _ _ m,← h.matchT _ _ _ _ _ _ n] at e
    dsimp only [H]; rw [wl]; exact e
  apply h.ind hpu
  apply h.allzero
  intro a b
  have sym (j k : I) (e : W H (P j) (P k) = 0) : W H (P k) (P j) = 0 := by rw [wf]; exact e
  have zu (j : I) : W H (P u) (P j) = 0 := suppOrth hr hu.2 _
  have zp (j : I) : W H (P p) (P j) = 0 := suppOrth hr hp.2 _
  have diag (j : I) : W H (P j) (P j) = 0 := by rw [ws,wf]; exact h.self j H
  have ezr := L z r v w (by simp [*]) (by simp [*]) gvw
  have evw := L v w z r (by simp [*]) (by simp [*]) gzr
  have ewr := L w r v z (by simp [*]) (by simp [*]) gvz
  have ewz := L w z v r (by simp [*]) (by simp [*]) gvr
  have evr := L v r w z (by simp [*]) (by simp [*]) gwz
  have evz := L v z w r (by simp [*]) (by simp [*]) gwr
  rcases cover hn a with ea|ea|ea|ea|ea|ea <;> subst a
  · exact zu _
  · exact zp _
  · rcases cover hn b with eb|eb|eb|eb|eb|eb <;> subst b
    · exact sym _ _ (zu _)
    · exact sym _ _ (zp _)
    · exact diag _
    · exact evw
    · exact evz
    · exact evr
  · rcases cover hn b with eb|eb|eb|eb|eb|eb <;> subst b
    · exact sym _ _ (zu _)
    · exact sym _ _ (zp _)
    · exact sym _ _ evw
    · exact diag _
    · exact ewz
    · exact ewr
  · rcases cover hn b with eb|eb|eb|eb|eb|eb <;> subst b
    · exact sym _ _ (zu _)
    · exact sym _ _ (zp _)
    · exact sym _ _ evz
    · exact sym _ _ ewz
    · exact diag _
    · exact ezr
  · rcases cover hn b with eb|eb|eb|eb|eb|eb <;> subst b
    · exact sym _ _ (zu _)
    · exact sym _ _ (zp _)
    · exact sym _ _ evr
    · exact sym _ _ ewr
    · exact sym _ _ ezr
    · exact diag _
end WMin
