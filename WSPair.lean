/- Use the pure y directions to prove full rank of the matrix of mixed coefficients. -/
import WFrame

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace WMin

def ypart (u : S) : E := ![u 3,u 4,u 5]
def pull (a b c : S) (q : E) : E →ₗ[K] K where
  toFun x := q 0*(b 1*c 2*x 0) + q 1*(c 2*a 0*x 1) + q 2*(a 0*b 1*x 2)
  map_add' := by intros; simp only [Pi.add_apply]; ring
  map_smul' := by intros; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring
variable {P : I → S} {D : I → E} {a b c d e f : I}

lemma Frame.ys (h : Frame P D) (de : d ≠ e) (df : d ≠ f) (ef : e ≠ f)
    (hd : Pure (P d)) (he : Pure (P e)) (hf : Pure (P f)) :
    Full (ypart (P d)) (ypart (P e)) (ypart (P f)) := by
  intro q eq
  let x := lc (q 0) (P d) (q 1) (P e) + q 2 • P f
  obtain ⟨d0,d1,d2⟩ := hd
  obtain ⟨e0,e1,e2⟩ := he
  obtain ⟨f0,f1,f2⟩ := hf
  have gx : x = 0 := by
    funext i
    fin_cases i
    · simp [x,d0,e0,f0]
    · simp [x,d1,e1,f1]
    · simp [x,d2,e2,f2]
    · exact congrFun eq 0
    · exact congrFun eq 1
    · exact congrFun eq 2
  obtain ⟨l,hl⟩ := h.dual d
  obtain ⟨m,hm⟩ := h.dual e
  obtain ⟨n,hn⟩ := h.dual f
  funext i; fin_cases i
  · simpa [x,lc,hl,de,df] using congrArg l gx
  · simpa [x,lc,hm,Ne.symm de,ef] using congrArg m gx
  · simpa [x,lc,hn,Ne.symm df,Ne.symm ef] using congrArg n gx

lemma Frame.singleImpossible (h : Frame P D) (hn : [a,b,c,d,e,f].Nodup)
    (ha : Rail 0 (P a)) (hb : Rail 1 (P b)) (hc : Rail 2 (P c))
    (hd : Pure (P d)) (he : Pure (P e)) (hf : Pure (P f)) : False := by
  have single := hn
  simp at single
  rcases single with ⟨⟨hab,hac,had,hae,haf⟩,⟨hbc,hbd,hbe,hbf⟩,⟨hcd,hce,hcf⟩,⟨hde,hdf⟩,hef⟩
  have hba := Ne.symm hab
  have hca := Ne.symm hac
  have hda := Ne.symm had
  have hea := Ne.symm hae
  have hfa := Ne.symm haf
  have hcb := Ne.symm hbc
  have hdb := Ne.symm hbd
  have heb := Ne.symm hbe
  have hfb := Ne.symm hbf
  have hdc := Ne.symm hcd
  have hec := Ne.symm hce
  have hfc := Ne.symm hcf
  have hed := Ne.symm hde
  have hfd := Ne.symm hdf
  have hfe := Ne.symm hef

  have hy := h.ys hde hdf hef hd he hf
  have h0 : P a 0 ≠ 0 := ha.1
  have h1 : P b 1 ≠ 0 := hb.1
  have h2 : P c 2 ≠ 0 := hc.1
  have inj : ∀ q, evaluate (D d) (D e) (D f) (tri (D a) (D b) (D c) q) = 0 → q = 0 := by
    intro q eq
    let L := pull (P a) (P b) (P c) q
    have aux (i j k : I) (hp : Pure (P i))
        (m1 : [b,c,i,j,k,a].Nodup) (m2 : [c,a,i,j,k,b].Nodup) (m3 : [a,b,i,j,k,c].Nodup)
        (g : T (D j) (D k) (combo (D a) (D b) (D c) q) = 0) :
        L (ypart (P i)) = 0 := by
      rw [tcombo,← h.matchT _ _ _ _ _ _ m1,← h.matchT _ _ _ _ _ _ m2,← h.matchT _ _ _ _ _ _ m3] at g
      obtain ⟨i0,i1,i2⟩ := hp
      simp only [W,i0,i1,i2,ha.2 1 (by decide) (by decide),ha.2 2 (by decide) (by decide),hb.2 0 (by decide) (by decide),hb.2 2 (by decide) (by decide),hc.2 0 (by decide) (by decide),hc.2 1 (by decide) (by decide),zero_mul,mul_zero,add_zero,zero_add] at g
      change q 0*(P b 1*P c 2*P i 3) + q 1*(P c 2*P a 0*P i 4) + q 2*(P a 0*P b 1*P i 5) = 0
      exact g
    have ld := aux d e f hd (by simp [*]) (by simp [*]) (by simp [*]) (congrFun eq 0)
    have le := aux e f d he (by simp [*]) (by simp [*]) (by simp [*]) (congrFun eq 1)
    have lf := aux f d e hf (by simp [*]) (by simp [*]) (by simp [*]) (congrFun eq 2)
    have vanish (x : E) : L x = 0 := by
      obtain ⟨p,rfl⟩ := span3 hy x
      simp [combo,lc,ld,le,lf]
    funext i; fin_cases i
    · simpa [L,pull,h1,h2] using vanish ![1,0,0]
    · simpa [L,pull,h2,h0] using vanish ![0,1,0]
    · simpa [L,pull,h0,h1] using vanish ![0,0,1]
  have full : Full (D a) (D b) (D c) := by
    intro q eq
    apply inj
    change evaluate _ _ _ (combo _ _ _ _) = 0
    rw [eq,map_zero]
  have sur := onto (F:=(evaluate (D d) (D e) (D f)).comp (tri (D a) (D b) (D c))) inj
  have hi := ontoInd (d:=D d) (e:=D e) (f:=D f)
    (fun x => by obtain ⟨q,hq⟩ := sur x; exact ⟨_,hq⟩)
  apply noSingle full hi
  · rw [← h.matchT d e f a b c (by simp [*])]; exact pureOrth hd he _
  · rw [← h.matchT e f c a b d (by simp [*])]; exact pureOrth he hf _
  · rw [← h.matchT d f c a b e (by simp [*])]; exact pureOrth hd hf _
  · rw [← h.matchT e f a b c d (by simp [*])]; exact pureOrth he hf _
  · rw [← h.matchT d f a b c e (by simp [*])]; exact pureOrth hd hf _
  · rw [← h.matchT e f b c a d (by simp [*])]; exact pureOrth he hf _
  · rw [← h.matchT d f b c a e (by simp [*])]; exact pureOrth hd hf _
end WMin
