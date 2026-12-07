import Mathlib

/-! End-to-end simultaneous epistemic PMMS and EFX for indivisible additive goods.
The public construction is `algorithm`, with its common witnesses checked by
`algorithm_certified`. Goods and agents use zero-based indices throughout. -/

namespace EndToEnd
open Finset
noncomputable section

/-! ## Raw allocations, additive values and two-way cuts -/

section

abbrev Valuation (n m : ℕ) := Fin n → Fin m → NNReal
/-- Each good has exactly one owner, including when the item type is empty. -/
abbrev Allocation (n m : ℕ) := Fin m → Fin n
def bundle {n m} (X : Allocation n m) (i : Fin n) : Finset (Fin m) :=
  univ.filter fun g => X g = i

variable {G : Type*} [DecidableEq G]
abbrev total (v : G → ℝ) (S : Finset G) := ∑ g ∈ S, v g
abbrev row {n m} (V : Valuation n m) (i : Fin n) (g : Fin m) : ℝ := V i g
def share (v : G → ℝ) (U : Finset G) : ℝ :=
  U.powerset.sup' ⟨∅, by simp⟩ fun D => min (total v D) (total v (U \ D))

def pmmsAt {n m} (α : ℝ) (V : Valuation n m) (X : Allocation n m) (i : Fin n) :=
  ∀ j ≠ i, α * share (row V i) (bundle X i ∪ bundle X j) ≤ total (row V i) (bundle X i)
def efxAt {n m} (β : ℝ) (V : Valuation n m) (X : Allocation n m) (i : Fin n) :=
  ∀ j ≠ i, ∀ h ∈ bundle X j,
    β * total (row V i) ((bundle X j).erase h) ≤ total (row V i) (bundle X i)
def PMMS {n m} (α : ℝ) (V : Valuation n m) (X : Allocation n m) := ∀ i, pmmsAt α V X i
def EFX {n m} (β : ℝ) (V : Valuation n m) (X : Allocation n m) := ∀ i, efxAt β V X i
def EPMMS {n m} (α : ℝ) (V : Valuation n m) (X : Allocation n m) :=
  ∀ i, ∃ Y : Allocation n m, bundle Y i = bundle X i ∧ pmmsAt α V Y i
def EpistemicEFX {n m} (β : ℝ) (V : Valuation n m) (X : Allocation n m) :=
  ∀ i, ∃ Y : Allocation n m, bundle Y i = bundle X i ∧ efxAt β V Y i

abbrev isAlphaEPMMS {n m} (α : ℝ) (V : Valuation n m) (X : Allocation n m) := EPMMS α V X
abbrev isBetaEpistemicEFX {n m} (β : ℝ) (V : Valuation n m) (X : Allocation n m) := EpistemicEFX β V X

omit [DecidableEq G] in
theorem total_nonneg {v : G → ℝ} (hv : ∀ g, 0 ≤ v g) (S : Finset G) : 0 ≤ total v S :=
  sum_nonneg fun g _ => hv g

omit [DecidableEq G] in
theorem total_mono {v : G → ℝ} (hv : ∀ g, 0 ≤ v g) {A B : Finset G} (h : A ⊆ B) :
    total v A ≤ total v B := sum_le_sum_of_subset_of_nonneg h fun g _ _ => hv g

omit [DecidableEq G] in
theorem item_le {v : G → ℝ} (hv : ∀ g, 0 ≤ v g) {S : Finset G} {g : G} (hg : g ∈ S) :
    v g ≤ total v S := single_le_sum (fun x _ => hv x) hg

theorem share_attained (v : G → ℝ) (U : Finset G) :
    ∃ D ⊆ U, share v U = min (total v D) (total v (U \ D)) := by
  obtain ⟨D,h,e⟩ := exists_mem_eq_sup' (s := U.powerset) ⟨∅, by simp⟩
    (fun D => min (total v D) (total v (U \ D)))
  exact ⟨D, mem_powerset.mp h, e⟩

theorem cut_le_share (v : G → ℝ) {U D : Finset G} (h : D ⊆ U) :
    min (total v D) (total v (U \ D)) ≤ share v U :=
  le_sup' (fun A => min (total v A) (total v (U \ A))) (mem_powerset.mpr h)

/-- A cut of a pair, with its restriction to each bundle recorded separately. -/
structure Cut (S J : Finset G) where
  L : Finset G
  R : Finset G
  A : Finset G
  B : Finset G
  own : L ∪ R = S
  rival : A ∪ B = J
  dl : Disjoint L R
  da : Disjoint A B

namespace Cut
variable {S J : Finset G} (c : Cut S J) (v : G → ℝ)
abbrev p := total v c.L + total v c.A
abbrev q := total v c.R + total v c.B
def flip : Cut S J := ⟨c.R,c.L,c.B,c.A,union_comm .. |>.trans c.own,
  union_comm .. |>.trans c.rival,c.dl.symm,c.da.symm⟩
theorem own_sum : total v c.L + total v c.R = total v S := by rw [← sum_union c.dl,c.own]
theorem rival_sum : total v c.A + total v c.B = total v J := by rw [← sum_union c.da,c.rival]
theorem sum_sides : c.p v + c.q v = total v S + total v J := by
  linarith only [c.own_sum v,c.rival_sum v]
end Cut

theorem optimal_cut (v : G → ℝ) {S J : Finset G} (dis : Disjoint S J) :
    ∃ c : Cut S J, share v (S ∪ J) ≤ c.p v ∧ share v (S ∪ J) ≤ c.q v := by
  obtain ⟨D,hD,he⟩ := share_attained v (S ∪ J)
  let c : Cut S J := ⟨S ∩ D,S \ D,J ∩ D,J \ D,by grind,by grind,by rw [Finset.disjoint_left]; grind,by rw [Finset.disjoint_left]; grind⟩
  have h₁ : c.L ∪ c.A = D := by dsimp [c]; grind
  have h₂ : c.R ∪ c.B = (S ∪ J) \ D := by dsimp [c]; grind
  have d₁ : Disjoint c.L c.A := dis.mono inter_subset_left inter_subset_left
  have d₂ : Disjoint c.R c.B := dis.mono sdiff_subset sdiff_subset
  exact ⟨c, by rw [Cut.p,← sum_union d₁,h₁,he]; exact min_le_left ..,
    by rw [Cut.q,← sum_union d₂,h₂,he]; exact min_le_right ..⟩

theorem half_total (v : G → ℝ) {S J : Finset G} (dis : Disjoint S J) :
    2 * share v (S ∪ J) ≤ total v S + total v J := by
  obtain ⟨c,h,k⟩ := optimal_cut v dis
  linarith only [h,k,c.sum_sides v]

theorem share_add_le {v : G → ℝ} (hv : ∀ g, 0 ≤ v g) (U E : Finset G) :
    share v (U ∪ E) ≤ share v U + total v E := by
  obtain ⟨D,hd,eq⟩ := share_attained v (U ∪ E)
  let A := U ∩ D
  have ha : A ⊆ U := inter_subset_left
  have hcut := cut_le_share v ha
  have first : total v D ≤ total v A + total v E := by
    have sub : D \ A ⊆ E := by dsimp [A]; grind
    have d : Disjoint (D ∩ A) (D \ A) := by rw [Finset.disjoint_left]; grind
    have e : D ∩ A ∪ (D \ A) = D := by grind
    have z := sum_union (f := v) d
    rw [e] at z
    linarith [total_mono hv sub, total_mono (v := v) hv (inter_subset_right (s₁ := D) (s₂ := A))]
  have second : total v ((U ∪ E) \ D) ≤ total v (U \ A) + total v E := by
    let B := (U ∪ E) \ D
    have sub : B \ U ⊆ E := by dsimp [B]; grind
    have sub' : B ∩ U ⊆ U \ A := by dsimp [A,B]; grind
    have d : Disjoint (B ∩ U) (B \ U) := by rw [Finset.disjoint_left]; grind
    have e : B ∩ U ∪ (B \ U) = B := by grind
    have z := sum_union (f := v) d
    rw [e] at z
    change total v B ≤ _
    linarith [total_mono hv sub, total_mono hv sub']
  rw [eq]
  grind

theorem adding_own_goods {v : G → ℝ} (hv : ∀ g, 0 ≤ v g) {α : ℝ} (ha : α ∈ Set.Icc 0 1)
    {S E J : Finset G} (dis : Disjoint S E)
    (h : α * share v (S ∪ J) ≤ total v S) :
    α * share v ((S ∪ E) ∪ J) ≤ total v (S ∪ E) := by
  rw [show S ∪ E ∪ J = (S ∪ J) ∪ E by grind, total, sum_union dis]
  have hl := mul_le_mul_of_nonneg_left (share_add_le hv (S ∪ J) E) ha.1
  have hr := mul_le_mul_of_nonneg_right ha.2 (total_nonneg hv E)
  linarith

end

/-! ## The local EFX cut argument and the threshold -/

section
variable {G : Type*} [DecidableEq G] {v : G → ℝ}

theorem pair_le (hv : ∀ g, 0 ≤ v g) {S : Finset G} {x y : G} (hx : x ∈ S) (hy : y ∈ S)
    (hne : x ≠ y) : v x + v y ≤ total v S := by
  have h : ({x,y} : Finset G) ⊆ S := by grind
  simpa [total,hne] using total_mono hv h

theorem Cut.meet {S J : Finset G} (c : Cut S J) (hv : ∀ g, 0 ≤ v g)
    (hp : total v S < c.p v) : c.A.Nonempty := by
  by_contra! hn
  have hz : total v c.A = 0 := by simp [hn,total]
  have := c.own_sum v
  have := total_nonneg hv c.R
  dsimp [Cut.p] at hp
  linarith

theorem local_efx_cut (hv : ∀ g, 0 ≤ v g) {S J : Finset G} (dis : Disjoint S J)
    {h : G} (hj : h ∈ J) (least : ∀ x ∈ J, v h ≤ v x)
    (efx : total v J - v h ≤ total v S)
    (marks : (∃ x ∈ S, total v J - v h ≤ v x) ∨
      (∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ v h ≤ v x ∧ v h ≤ v y)) :
    5 / 6 * share v (S ∪ J) ≤ total v S := by
  classical
  obtain ⟨c,hp,hq⟩ := optimal_cut v dis
  let M := share v (S ∪ J)
  change M ≤ _ at hp hq
  change 5 / 6 * M ≤ _
  by_cases hw : M ≤ total v S
  · linarith [total_nonneg hv S]
  have light (k : Cut S J) (hk : M ≤ k.p v) : v h ≤ total v k.A := by
    obtain ⟨a,ha⟩ := k.meet hv (by linarith)
    exact (least a (k.rival ▸ mem_union_left _ ha)).trans (item_le hv ha)
  have os := c.own
  have js := c.rival
  rcases marks with ⟨x,hx,hbig⟩ | ⟨x,hx,y,hy,ne,dx,dy⟩
  · have excl (k : Cut S J) (h₁ : M ≤ k.p v) (h₂ : M ≤ k.q v) (hk : x ∈ k.L) : False := by
      have hb := item_le hv hk
      have hd := light k h₁
      have hs := k.sum_sides v
      dsimp [Cut.p] at hs h₁
      linarith
    rcases (show x ∈ c.L ∪ c.R by rwa [os]) |> mem_union.mp with l|r
    · exact (excl c hp hq l).elim
    · exact (excl c.flip hq hp r).elim
  · have solveSide (k : Cut S J) (h₁ : M ≤ k.p v) (h₂ : M ≤ k.q v) (hk : h ∈ k.A) :
        3 * v h ≤ k.p v ∨ 3 * v h ≤ k.q v := by
      by_contra! bad
      have la := light k h₁
      have lb : v h ≤ total v k.B := light k.flip h₂
      have kx : x ∈ k.L ∨ x ∈ k.R := mem_union.mp (by rwa [k.own])
      have ky : y ∈ k.L ∨ y ∈ k.R := mem_union.mp (by rwa [k.own])
      have separate : v h ≤ total v k.L ∧ v h ≤ total v k.R := by
        rcases kx with l|r <;> rcases ky with l'|r'
        · have := pair_le hv l l' ne; dsimp [Cut.p,Cut.q] at bad; exfalso; linarith
        · exact ⟨dx.trans (item_le hv l),dy.trans (item_le hv r')⟩
        · exact ⟨dy.trans (item_le hv l'),dx.trans (item_le hv r)⟩
        · have := pair_le hv r r' ne; dsimp [Cut.p,Cut.q] at bad; exfalso; linarith
      have single : k.A = {h} := by
        apply Subset.antisymm _ (singleton_subset_iff.mpr hk)
        intro a ha
        by_contra! no
        have ne' : a ≠ h := by simpa using no
        have := pair_le hv ha hk ne'
        have := least a (k.rival ▸ mem_union_left _ ha)
        dsimp [Cut.p,Cut.q] at bad
        linarith [separate.1,bad.1]
      have e : total v k.A = v h := by simp [single,total]
      dsimp [Cut.p] at h₁
      linarith [separate.2,k.own_sum v]
    have bound : 3 * v h ≤ c.p v ∨ 3 * v h ≤ c.q v := by
      rcases mem_union.mp (js ▸ hj) with a|b
      · exact solveSide c hp hq a
      · exact (solveSide c.flip hq hp b).symm
    rcases bound with b|b <;> linarith only [b,hp,hq,c.sum_sides v,efx]

def leastValue (v : G → ℝ) (S : Finset G) := if h : S.Nonempty then S.inf' h v else 0
def threshold (β : ℝ) (v : G → ℝ) (S : Finset G) :=
  max (β * total v S) (min (total v S) (5 / 7 * (total v S + leastValue v S)))
def factor (β : ℝ) := 4 / (2 + 3 * β)
theorem factor_bounds {β : ℝ} (hβ : β ∈ Set.Icc (14/15 : ℝ) 1) :
    0 ≤ factor β ∧ factor β ≤ 5/6 := by
  obtain ⟨lo,hi⟩ := hβ
  have hd : 0 < 2 + 3 * β := by linarith
  exact ⟨div_nonneg (by norm_num) hd.le,(div_le_iff₀ hd).mpr (by linarith)⟩

omit [DecidableEq G] in
theorem least_le {S : Finset G} {x : G} (hx : x ∈ S) : leastValue v S ≤ v x := by
  simp only [leastValue,dif_pos (show S.Nonempty from ⟨x,hx⟩)]
  exact inf'_le _ hx

omit [DecidableEq G] in
theorem le_least {S : Finset G} (hs : S.Nonempty) {d : ℝ}
    (hd : ∀ x ∈ S, d ≤ v x) : d ≤ leastValue v S := by
  simp only [leastValue,dif_pos hs]
  exact le_inf' _ _ hd

omit [DecidableEq G] in
theorem threshold_le (hv : ∀ g, 0 ≤ v g) {β : ℝ} (hi : β ≤ 1) (S : Finset G) :
    threshold β v S ≤ total v S := by
  apply max_le _ (min_le_left ..)
  simpa using mul_le_mul_of_nonneg_right hi (total_nonneg hv S)

theorem scaled_of_sixth (hv : ∀ g, 0 ≤ v g) {β : ℝ} (hβ : β ∈ Set.Icc (14/15 : ℝ) 1)
    {S J : Finset G} (hs : 5/6 * share v (S ∪ J) ≤ total v S) :
    factor β * share v (S ∪ J) ≤ total v S := by
  obtain ⟨D,_,eq⟩ := share_attained v (S ∪ J)
  have hn : 0 ≤ share v (S ∪ J) := eq ▸ le_min (total_nonneg hv _) (total_nonneg hv _)
  exact (mul_le_mul_of_nonneg_right (factor_bounds hβ).2 hn).trans hs

end

/-! ## The last insertion and the last exchange -/

section
variable {G : Type*} [DecidableEq G] {v : G → ℝ}

/-- Data retained about a rival whose last insertion did not meet the half-total bound. -/
structure Heavy (v : G → ℝ) (J : Finset G) (u : ℝ) : Prop where
  history : ∃ (B : Finset G) (h : G), h ∉ B ∧ insert h B = J ∧ B.Nonempty ∧ B.card ≤ 2 ∧
    (∀ x ∈ B, v h ≤ v x) ∧ total v B ≤ u ∧ 2 * v h ≤ u

theorem Heavy.mono {J : Finset G} {u w : ℝ} (hist : Heavy v J u) (hu : u ≤ w) :
    Heavy v J w := by
  obtain ⟨B,h,out,eq,ne,sz,least,b,g⟩ := hist.history
  exact ⟨B,h,out,eq,ne,sz,least,b.trans hu,g.trans hu⟩

theorem insertion_shape {B : Finset G} {h : G} (out : h ∉ B) (ne : B.Nonempty)
    (least : ∀ x ∈ B, v h ≤ v x) {β u : ℝ} (source : threshold β v B ≤ u)
    (double : 2 * v h ≤ u) :
    total v (insert h B) ≤ 7/5 * u ∨ Heavy v (insert h B) u := by
  have ht := (le_max_right _ _).trans source
  have hg := le_least ne least
  by_cases light : total v (insert h B) ≤ 7/5*u
  · exact Or.inl light
  · right
    rw [total,sum_insert out] at light
    have hi : u < 5/7 * (total v B + leastValue v B) := by linarith
    have hb := (min_le_iff.mp ht).resolve_right hi.not_ge
    have d : 2/5 * total v B < leastValue v B := by linarith
    have size : B.card ≤ 2 := by
      by_contra! big
      have count : (B.card : ℝ) * leastValue v B ≤ total v B := by
        simpa using (sum_le_sum (s := B) (f := fun _ => leastValue v B) fun x hx => least_le hx)
      have cn : (3 : ℝ) ≤ B.card := by exact_mod_cast big
      have pos : 0 < leastValue v B := by linarith only [d,light,hb,double]
      nlinarith [mul_le_mul_of_nonneg_right cn pos.le]
    exact ⟨B,h,out,rfl,ne,size,least,hb,double⟩

theorem exchanged_heavy (hv : ∀ g, 0 ≤ v g) {β : ℝ} (hβ : β ∈ Set.Icc (14/15 : ℝ) 1)
    {S J : Finset G} (dis : Disjoint S J) {u : ℝ}
    (hist : Heavy v J u) (edgeBound : u ≤ threshold β v S) :
    factor β * share v (S ∪ J) ≤ total v S := by
  classical
  obtain ⟨B,h,out,rfl,ne,sz,low,hb,hg⟩ := hist.history
  let w := total v S
  let b := total v B
  let g := v h
  let d := leastValue v S
  let M := share v (S ∪ insert h B)
  change b ≤ u at hb
  change 2*g ≤ u at hg
  change factor β * M ≤ w
  have ej : total v (insert h B) = g + b := sum_insert out
  have half : 2*M ≤ w+b+g := by linarith only [half_total v dis,ej]
  have uw : u ≤ w := edgeBound.trans (threshold_le hv hβ.2 S)
  obtain ⟨lo,hi⟩ := hβ
  by_cases base : u ≤ β*w
  · rw [factor, div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 2+3*β)]
    nlinarith only [half,hb,hg,base]
  have upper : u ≤ 5/7*(w+d) := by
    exact (le_max_iff.mp edgeBound |>.resolve_left base).trans (min_le_right ..)
  have dlower : 23/75*w < d := by
    have := mul_le_mul_of_nonneg_right lo (total_nonneg hv S)
    dsimp [w] at *
    linarith
  have dupper : u ≤ 4/5*w + d/2 := by linarith only [uw,upper]
  apply scaled_of_sixth hv ⟨lo,hi⟩
  change 5/6*M ≤ w
  by_cases small : M ≤ w
  · linarith [total_nonneg hv S]
  obtain ⟨c,hp,hq⟩ := optimal_cut v dis
  change M ≤ _ at hp hq
  have side (k : Cut S (insert h B)) (h₁ : M ≤ k.p v) (h₂ : M ≤ k.q v) :
      total v k.L ≤ w - d := by
    obtain ⟨a,ha⟩ := k.meet hv (by linarith)
    have ja : a ∈ insert h B := k.rival ▸ mem_union_left _ ha
    have ga : g ≤ v a := by rcases mem_insert.mp ja with rfl|l; exact le_rfl; exact low _ l
    have aSum := item_le hv ha
    have sums := k.rival_sum v
    rw [ej] at sums
    have br : k.R.Nonempty := by
      by_contra! empty
      have e : total v k.R = 0 := by simp [empty,total]
      dsimp [Cut.q] at h₂
      linarith
    obtain ⟨x,hx⟩ := br
    have sx : x ∈ S := k.own ▸ mem_union_right _ hx
    have dx : d ≤ total v k.R := (least_le sx).trans (item_le hv hx)
    linarith only [dx,k.own_sum v]
  have sideA := side c hp hq
  have sideB : total v c.R ≤ w-d := side c.flip hq hp
  have js := c.rival
  have bothA := c.meet hv (by linarith : w < c.p v)
  have bothB : c.B.Nonempty := c.flip.meet hv (by linarith : w < c.q v)
  have cards := card_union_of_disjoint c.da
  rw [js,card_insert_of_notMem out] at cards
  have oneValue (K : Finset G) (non : K.Nonempty) (size : K.card ≤ 1) :
      ∃ x ∈ K, total v K = v x := by
    obtain ⟨x,rfl⟩ := card_eq_one.mp (by have := non.card_pos; omega : K.card = 1)
    exact ⟨x,by simp,by simp [total]⟩
  dsimp [Cut.p,Cut.q] at hp hq
  by_cases single : B.card ≤ 1
  · have a := bothA.card_pos
    have b' := bothB.card_pos
    obtain ⟨x,hx,ex⟩ := oneValue c.A bothA (by omega)
    obtain ⟨y,hy,ey⟩ := oneValue c.B bothB (by omega)
    have memh : h ∈ c.A ∨ h ∈ c.B := mem_union.mp (by rw [js]; exact mem_insert_self ..)
    rcases memh with l|r
    · have eq := card_le_one.mp (show c.A.card ≤ 1 by omega) h l x hx
      subst x
      linarith
    · have eq := card_le_one.mp (show c.B.card ≤ 1 by omega) h r y hy
      subst y
      linarith
  · obtain ⟨x,hx,y,hy,nxy⟩ := one_lt_card.mp (lt_of_not_ge single)
    have bound (z : G) (hz : z ∈ insert h B) : v z ≤ b-g := by
      rcases mem_insert.mp hz with rfl|bz
      · linarith [pair_le hv hx hy nxy,low x hx,low y hy]
      · by_cases same : z = x
        · subst z; linarith [pair_le hv hx hy nxy,low y hy]
        · linarith [pair_le hv bz hx same,low x hx]
    have final : M ≤ w-d+b-g := by
      by_cases ca : c.A.card ≤ 1
      · obtain ⟨z,hz,e⟩ := oneValue c.A bothA ca
        linarith [bound z (js ▸ mem_union_left _ hz)]
      · obtain ⟨z,hz,e⟩ := oneValue c.B bothB (by omega)
        linarith [bound z (js ▸ mem_union_right _ hz)]
    linarith only [final,half,hb,dupper]

end

/-! ## Envy cycles and source selection -/

section
variable {I : Type*} [Fintype I] [Nonempty I]

def Follows (edge : I → I → Prop) (σ : Equiv.Perm I) :=
  σ.IsCycle ∧ ∀ i, σ i ≠ i → edge i (σ i)

theorem source_of_no_cycle {edge : I → I → Prop} (irr : ∀ i, ¬edge i i)
    (none : ¬∃ σ, Follows edge σ) : ∃ j, ∀ i, ¬edge i j := by
  classical
  by_contra! no
  choose f hf using no
  let closed (s : Finset I) := s.Nonempty ∧ s.image f ⊆ s
  let family := univ.filter closed
  have hu : univ ∈ family := mem_filter.mpr ⟨mem_univ _,univ_nonempty,subset_univ _⟩
  obtain ⟨s,hs,hmin⟩ := exists_min_image family card ⟨_,hu⟩
  obtain ⟨ne,sub⟩ := (mem_filter.mp hs).2
  have hi : s.image f ∈ family :=
    mem_filter.mpr ⟨mem_univ _,ne.image f,image_subset_image sub⟩
  have eq := eq_of_subset_of_card_le sub (hmin _ hi)
  let F (x : I) := if x ∈ s then f x else x
  have surj : Function.Surjective F := by
    intro x
    by_cases hx : x ∈ s
    · obtain ⟨y,hy,e⟩ := mem_image.mp (show x ∈ s.image f by rwa [eq])
      exact ⟨y,by simp [F,hy,e]⟩
    · exact ⟨x,by simp [F,hx]⟩
  let τ := Equiv.ofBijective F ((Finite.injective_iff_surjective.mpr surj).bijective_of_finite)
  let σ : Equiv.Perm I := τ.symm
  have step (x : I) (hx : σ x ≠ x) : edge x (σ x) := by
    have h : F (σ x) = x := τ.apply_symm_apply x
    by_cases hy : σ x ∈ s
    · have e : f (σ x) = x := by simpa [F,hy] using h
      exact Eq.mp (congrArg (fun z => edge z (σ x)) e) (hf (σ x))
    · exact (hx (by simpa [F,hy] using h)).elim
  obtain ⟨x,hx⟩ := ne
  have fx : F x ≠ x := by
    simp only [F,if_pos hx]
    intro e
    exact irr x (by simpa only [e] using hf x)
  have moved : σ (τ x) ≠ τ x := by change τ.symm (τ x) ≠ τ x; rw [τ.symm_apply_apply]; exact fx.symm
  apply none
  refine ⟨σ.cycleOf (τ x),σ.isCycle_cycleOf moved,?_⟩
  intro y hy
  rw [Equiv.Perm.cycleOf_apply] at hy ⊢
  split at hy <;> rename_i h
  · simpa [h] using step y hy
  · exact (hy rfl).elim

variable {n : ℕ}
abbrev Bundles (n : ℕ) := Fin n → Finset ℕ
abbrev Rows (n : ℕ) := Fin n → ℕ → ℝ
def edge (β : ℝ) (v : Rows n) (X : Bundles n) (i j : Fin n) :=
  total (v i) (X i) < threshold β (v i) (X j)

/-- Bundle labels stay fixed while the ownership permutation changes. -/
def debts (β : ℝ) (v : Rows n) (X : Bundles n) (π : Equiv.Perm (Fin n)) :=
  univ.filter (fun p : Fin n × Fin n => total (v p.1) (X (π p.1)) < threshold β (v p.1) (X p.2))

theorem rotated_values {β : ℝ} {v : Rows n} (hv : ∀ i g, 0 ≤ v i g) (hi : β ≤ 1)
    {X : Bundles n} {σ : Equiv.Perm (Fin n)} (f : Follows (edge β v X) σ) (i : Fin n) :
    total (v i) (X i) ≤ total (v i) (X (σ i)) := by
  by_cases h : σ i = i
  · rw [h]
  · exact (f.2 i h).le.trans (threshold_le (hv i) hi _)

theorem fewer_debts {β : ℝ} {v : Rows n} (hv : ∀ i g, 0 ≤ v i g) (hi : β ≤ 1)
    (X : Bundles n) (π σ : Equiv.Perm (Fin n)) (f : Follows (edge β v (X ∘ π)) σ) :
    (debts β v X (σ.trans π)).card < (debts β v X π).card := by
  apply card_lt_card
  have sub : debts β v X (σ.trans π) ⊆ debts β v X π := by
    intro p hp
    exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (rotated_values hv hi f p.1) (mem_filter.mp hp).2⟩
  apply (ssubset_iff_of_subset sub).mpr
  obtain ⟨i,mi,_⟩ := f.1
  refine ⟨(i,π (σ i)),mem_filter.mpr ⟨mem_univ _,f.2 i mi⟩,?_⟩
  intro h
  exact (not_lt_of_ge (threshold_le (hv i) hi _)) (mem_filter.mp h).2

/-- Run cycle elimination, threading any invariant preserved by one rotation. -/
def clearCycles [NeZero n] (β : ℝ) (v : Rows n) (hv : ∀ i g, 0 ≤ v i g) (hi : β ≤ 1)
    (X : Bundles n) (P : Bundles n → Prop)
    (rotate : ∀ Y σ, P Y → Follows (edge β v Y) σ → P (Y ∘ σ))
    (π : Equiv.Perm (Fin n)) (inv : P (X ∘ π)) :
    {z : Bundles n × Fin n // P z.1 ∧ ∀ i, ¬ edge β v z.1 i z.2} := by
  classical
  by_cases h : ∃ σ, Follows (edge β v (X ∘ π)) σ
  · exact clearCycles β v hv hi X P rotate (h.choose.trans π) (rotate (X ∘ π) h.choose inv h.choose_spec)
  · have src := source_of_no_cycle (edge := edge β v (X ∘ π))
        (fun i => not_lt_of_ge (threshold_le (hv i) hi _)) h
    exact ⟨⟨X ∘ π,src.choose⟩,inv,src.choose_spec⟩
termination_by (debts β v X π).card
decreasing_by exact fewer_debts hv hi _ _ _ h.choose_spec

end

/-! ## The rotation count -/

section
variable {n : ℕ}

theorem debts_bound (β : ℝ) (v : Rows n) (hv : ∀ i g, 0 ≤ v i g) (hi : β ≤ 1)
    (X : Bundles n) (π : Equiv.Perm (Fin n)) : (debts β v X π).card ≤ n*(n-1) := by
  classical
  let diag := univ.image (fun i : Fin n => (i,π i))
  have sz : diag.card = n := by
    rw [show diag = _ from rfl,card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e),
      card_univ,Fintype.card_fin]
  have sub : debts β v X π ⊆ diagᶜ := by
    intro p hp
    apply mem_compl.mpr
    rintro hh
    obtain ⟨i,_,rfl⟩ := mem_image.mp hh
    exact (not_lt_of_ge (threshold_le (hv i) hi _)) (mem_filter.mp hp).2
  have le := card_le_card sub
  simpa only [card_compl,Fintype.card_prod,Fintype.card_fin,sz,Nat.mul_sub,Nat.mul_one] using le

/-- Any sequence between two consecutive insertions uses at most n(n-1) rotations. -/
inductive Rotations (β : ℝ) (v : Rows n) (X : Bundles n) :
    Equiv.Perm (Fin n) → ℕ → Prop
  | stop (π) : Rotations β v X π 0
  | step {π σ : Equiv.Perm (Fin n)} {t} : Follows (edge β v (X ∘ π)) σ → Rotations β v X (σ.trans π) t →
      Rotations β v X π (t+1)

theorem rotation_bound {β : ℝ} {v : Rows n} (hv : ∀ i g, 0 ≤ v i g) (hi : β ≤ 1)
    {X : Bundles n} {π : Equiv.Perm (Fin n)} {t : ℕ} (r : Rotations β v X π t) :
    t ≤ n*(n-1) := by
  apply le_trans _ (debts_bound β v hv hi X π)
  induction r with
  | stop => exact Nat.zero_le _
  | step f _ ih => have := fewer_debts hv hi _ _ _ f; omega

end

/-! ## Initialization with nested pairs and singletons -/

section
variable {n : ℕ}
def mate (n a : ℕ) := 2*n-1-a
def seed (k : ℕ) (a : Fin n) : Finset ℕ :=
  if a.val < k then {a.val} else {a.val,mate n a.val}
theorem seed_mem {k x : ℕ} {a : Fin n} :
    x ∈ seed k a ↔ x = a.val ∨ (k ≤ a.val ∧ x = mate n a.val) := by
  unfold seed
  split <;> simp_all [not_lt]

def eligible (v : Rows n) (k : ℕ) : Finset (Fin n) := univ.filter
  fun i => ∀ a : Fin n, k ≤ a.val → v i k ≤ v i a.val + v i (mate n a.val)

def feasible (v : Rows n) (k : ℕ) := k < n ∧ n-k ≤ (eligible v k).card

theorem feasible_last [NeZero n] (v : Rows n) (hv : ∀ i x, 0 ≤ v i x) : feasible v (n-1) := by
  have hn := NeZero.pos n
  have e : eligible v (n-1) = univ := by
    ext i
    simp only [eligible,mem_filter,mem_univ,true_and,iff_true]
    intro a ha
    rw [show a.val = n-1 by omega]
    linarith [hv i (mate n (n-1))]
  exact ⟨by omega,by rw [e,card_univ,Fintype.card_fin]; omega⟩

theorem failed_pair {v : Rows n} (ord : ∀ i, Antitone (v i)) {k t : ℕ}
    (ht : 2*n-1-k ≤ t) {i : Fin n} (bad : i ∉ eligible v k) : 2 * v i t ≤ v i k := by
  simp only [eligible,mem_filter,mem_univ,true_and,not_forall] at bad
  obtain ⟨a,ha⟩ := bad
  push Not at ha
  obtain ⟨hk,hv⟩ := ha
  have hn := a.isLt
  have l := ord i (show a.val ≤ t by omega)
  have r := ord i (show mate n a.val ≤ t by unfold mate; omega)
  linarith

/-- The least feasible split, and the permutation assigning its singleton and paired slots. -/
structure Initialization (v : Rows n) where
  k : ℕ
  feasible_k : feasible v k
  first_k : ∀ l < k, ¬feasible v l
  slot : Equiv.Perm (Fin n)
  single : ∀ i, (slot i).val < k → 2*v i (2*n-k) ≤ v i (k-1)
  paired : ∀ i, k ≤ (slot i).val → i ∈ eligible v k

def initialBundles [NeZero n] (v : Rows n) (hv : ∀ i x, 0 ≤ v i x) (ord : ∀ i, Antitone (v i)) :
    Initialization v := by
  classical
  let ex : ∃ k, feasible v k := ⟨_,feasible_last v hv⟩
  let k := Nat.find ex
  have ok : feasible v k := Nat.find_spec ex
  have hk := ok.1
  have enough := ok.2
  have minimal : ∀ l < k, ¬ feasible v l := fun _ => Nat.find_min ex
  let Q := univ.filter (fun i : Fin n => 2*v i (2*n-k) ≤ v i (k-1))
  let bad := (eligible v k)ᶜ
  have sub : bad ⊆ Q := by
    intro i hi
    have fail := mem_compl.mp hi
    exact mem_filter.mpr ⟨mem_univ _,(failed_pair ord (by omega) fail).trans (ord i (by omega))⟩
  have cb : bad.card ≤ k := by simp only [bad,card_compl,Fintype.card_fin]; omega
  have cq : k ≤ Q.card := by
    by_cases hz : k = 0
    · omega
    have less := minimal (k-1) (by omega)
    have short : (eligible v (k-1)).card < n-(k-1) := by
      by_contra! h
      exact less ⟨by omega,h⟩
    have ss : (eligible v (k-1))ᶜ ⊆ Q := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,failed_pair ord (by omega) (mem_compl.mp hi)⟩
    have cc := card_le_card ss
    simp only [card_compl,Fintype.card_fin] at cc
    omega
  let existsC := exists_subsuperset_card_eq sub cb cq
  let C := existsC.choose
  obtain ⟨bc,cq',size⟩ := existsC.choose_spec
  let early := Iio (⟨k,hk⟩ : Fin n)
  have sz : early.card = k := by simp [early]
  let e : C ≃ early := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using size.trans sz.symm)
  let σ := Equiv.extendSubtype (p := fun x => x ∈ C) (q := fun x => x ∈ early) e
  have mem (i : Fin n) : (σ i).val < k ↔ i ∈ C := by
    constructor
    · intro h
      by_contra z
      exact e.extendSubtype_not_mem i z (mem_Iio.mpr h)
    · intro h
      exact (mem_Iio.mp (e.extendSubtype_mem i h) : σ i < (⟨k,hk⟩ : Fin n))
  refine ⟨k,ok,minimal,σ,fun i h => (mem_filter.mp (cq' ((mem i).mp h))).2,?_⟩
  intro i h
  by_contra z
  exact (not_lt.mpr h) ((mem i).mpr (bc (mem_compl.mpr z)))

theorem seed_partition {k : ℕ} (hk : k < n) (g : ℕ) :
    (∃ a : Fin n, g ∈ seed k a) ↔ g < 2*n-k := by
  constructor
  · rintro ⟨a,h⟩
    have := a.isLt
    rw [seed_mem] at h
    unfold mate at h
    omega
  · intro h
    by_cases l : g < n
    · exact ⟨⟨g,l⟩,seed_mem.mpr (Or.inl rfl)⟩
    · refine ⟨⟨mate n g, by unfold mate; omega⟩,seed_mem.mpr (.inr ⟨?_,?_⟩)⟩ <;>
        dsimp [mate] <;> omega

theorem seed_disjoint {k : ℕ} {a b : Fin n} (ne : a ≠ b) : Disjoint (seed k a) (seed k b) := by
  rw [Finset.disjoint_left]
  intro x h j
  rw [seed_mem] at h j
  have := a.isLt
  have := b.isLt
  apply ne
  apply Fin.ext
  unfold mate at h j
  omega

theorem singleton_share (v : ℕ → ℝ) (hv : ∀ x, 0 ≤ v x) {S : Finset ℕ} {x : ℕ}
    (dis : Disjoint S {x}) : share v (S ∪ {x}) ≤ total v S := by
  obtain ⟨c,hp,hq⟩ := optimal_cut v dis
  by_contra! no
  obtain ⟨a,ha⟩ := c.meet hv (no.trans_le hp)
  obtain ⟨b,hb⟩ := c.flip.meet hv (no.trans_le hq)
  have da := c.da
  have ja : a ∈ ({x} : Finset ℕ) := c.rival ▸ mem_union_left _ ha
  have jb : b ∈ ({x} : Finset ℕ) := c.rival ▸ mem_union_right _ hb
  exact Finset.disjoint_left.mp da ha (show a ∈ c.B from (mem_singleton.mp ja).trans
    (mem_singleton.mp jb).symm ▸ hb)

theorem seed_comparison {v : ℕ → ℝ} (hv : ∀ x, 0 ≤ v x) (ord : Antitone v)
    {β : ℝ} (hβ : β ∈ Set.Icc (14/15 : ℝ) 1) {k : ℕ} {S : Finset ℕ} {a b : Fin n}
    (sub : seed k a ⊆ S) (dis : Disjoint S (seed k b)) (cap : v k ≤ total v S) :
    factor β * share v (S ∪ seed k b) ≤ total v S := by
  apply scaled_of_sixth hv hβ
  by_cases early : b.val < k
  · rw [seed,if_pos early] at dis ⊢
    linarith [singleton_share v hv dis,total_nonneg hv S]
  have hn := b.isLt
  have hn' := a.isLt
  have ne : b.val ≠ mate n b.val := by unfold mate; omega
  have val : total v (seed k b) = v b.val + v (mate n b.val) := by simp [seed,early,total,ne]
  have least : ∀ x ∈ seed k b, v (mate n b.val) ≤ v x := by
    intro x hx
    rcases seed_mem.mp hx with rfl|⟨_,rfl⟩
    · exact ord (by unfold mate; omega)
    · exact le_rfl
  have ax := sub (seed_mem.mpr (Or.inl rfl))
  apply local_efx_cut hv dis (seed_mem.mpr (.inr ⟨by omega,rfl⟩)) least
  · rw [val]; linarith [ord (show k ≤ b.val by omega)]
  by_cases outer : a.val ≤ b.val
  · exact .inl ⟨a.val,ax,by rw [val]; linarith [ord outer]⟩
  · have am := sub (seed_mem.mpr (.inr ⟨by omega,rfl⟩))
    exact .inr ⟨a.val,ax,mate n a.val,am,by unfold mate; omega,
      ord (by unfold mate; omega),ord (by unfold mate; omega)⟩

end

/-! ## Invariants of the ordered algorithm -/

section
variable {n : ℕ} {v : Rows n} {β : ℝ} {k p : ℕ} {X : Bundles n}

/-- At stage p the allocated positions are exactly 0 through p-1. The history field
also covers the observer's own bundle, since a later rotation can give it to a rival. -/
structure Invariant (v : Rows n) (β : ℝ) (k p : ℕ) (X : Bundles n) : Prop where
  cover : ∀ g, (∃ i, g ∈ X i) ↔ g < p
  dis : ∀ i j, i ≠ j → Disjoint (X i) (X j)
  seedSub : ∀ i, ∃ a : Fin n, seed k a ⊆ X i
  cap : ∀ i, v i k ≤ total (v i) (X i)
  double : ∀ i, 2*v i p ≤ total (v i) (X i)
  efx : ∀ i j, ∀ x ∈ X j, β * total (v i) ((X j).erase x) ≤ total (v i) (X i)
  pmms : ∀ i j, i ≠ j → factor β * share (v i) (X i ∪ X j) ≤ total (v i) (X i)
  history : ∀ i j, (∃ a : Fin n, X j = seed k a) ∨
    total (v i) (X j) ≤ 7/5 * total (v i) (X i) ∨ Heavy (v i) (X j) (total (v i) (X i))

theorem initial_invariant (hv : ∀ i x, 0 ≤ v i x) (ord : ∀ i, Antitone (v i))
    (hβ : β ∈ Set.Icc (14/15 : ℝ) 1) (init : Initialization v) :
    Invariant v β init.k (2*n-init.k) (fun i => seed init.k (init.slot i)) := by
  let X (i : Fin n) := seed init.k (init.slot i)
  let k := init.k
  have sizes := init.feasible_k.1
  have own (i : Fin n) : v i k ≤ total (v i) (X i) ∧ 2*v i (2*n-k) ≤ total (v i) (X i) := by
    let a := init.slot i
    have hn := a.isLt
    by_cases e : a.val < k
    · have eq : X i = {a.val} := if_pos e
      simp only [eq,total,sum_singleton]
      exact ⟨ord i e.le,(init.single i e).trans (ord i (by omega))⟩
    · have eq : X i = {a.val,mate n a.val} := if_neg e
      have ne : a.val ≠ mate n a.val := by unfold mate; omega
      have ok := (mem_filter.mp (init.paired i (Nat.le_of_not_lt e))).2 a (by omega)
      simp only [eq,total,sum_pair ne]
      have l := ord i (show a.val ≤ 2*n-k by omega)
      have r := ord i (show mate n a.val ≤ 2*n-k by unfold mate; omega)
      exact ⟨ok,by linarith⟩
  have dis (i j : Fin n) (ne : i ≠ j) : Disjoint (X i) (X j) := seed_disjoint (init.slot.injective.ne ne)
  refine ⟨?_,dis,fun i => ⟨init.slot i,Subset.rfl⟩,fun i => (own i).1,fun i => (own i).2,?_,?_,
    fun _ j => .inl ⟨init.slot j,rfl⟩⟩
  · intro g
    exact (init.slot.surjective.exists (p := fun a => g ∈ seed init.k a)).symm.trans (seed_partition sizes g)
  · intro i j x hx
    let a := init.slot j
    change x ∈ seed k a at hx
    change β * total (v i) ((seed k a).erase x) ≤ total (v i) (X i)
    have rem : total (v i) ((seed k a).erase x) ≤ total (v i) (X i) := by
      by_cases e : a.val < k
      · simp [seed,e] at hx ⊢
        subst x
        simpa [total] using total_nonneg (hv i) (X i)
      · have hn := a.isLt
        have ne : a.val ≠ mate n a.val := by unfold mate; omega
        have hc := (ord i (show k ≤ a.val by omega)).trans (own i).1
        have hm := (ord i (show a.val ≤ mate n a.val by unfold mate; omega)).trans hc
        rcases seed_mem.mp hx with rfl|⟨_,rfl⟩ <;> simp [seed,e,ne,ne.symm,total] <;> assumption
    exact (mul_le_of_le_one_left (total_nonneg (hv i) _) hβ.2).trans rem
  · intro i j ne
    exact seed_comparison (hv i) (ord i) hβ Subset.rfl (dis i j ne) (own i).1

theorem rotated_invariant (hv : ∀ i g, 0 ≤ v i g) (ord : ∀ i, Antitone (v i))
    (hβ : β ∈ Set.Icc (14/15 : ℝ) 1) (inv : Invariant v β k p X)
    {σ : Equiv.Perm (Fin n)} (f : Follows (edge β v X) σ) : Invariant v β k p (X ∘ σ) := by
  have mono := rotated_values hv hβ.2 f
  refine ⟨fun g => ?_,fun i j ne => inv.dis _ _ (σ.injective.ne ne),fun i => inv.seedSub (σ i),
    fun i => (inv.cap i).trans (mono i),fun i => (inv.double i).trans (mono i),
    fun i j x hx => (inv.efx i (σ j) x hx).trans (mono i),?_,?_⟩
  · exact (σ.surjective.exists (p := fun a => g ∈ X a)).symm.trans (inv.cover g)
  · intro i j ne
    change factor β * share (v i) (X (σ i) ∪ X (σ j)) ≤ _
    by_cases fixed : σ i = i
    · have neq := σ.injective.ne ne
      rw [fixed] at neq
      change factor β * share (v i) (X (σ i) ∪ X (σ j)) ≤ total (v i) (X (σ i))
      rw [fixed]; exact inv.pmms i _ neq
    have dis := inv.dis _ _ (σ.injective.ne ne)
    rcases inv.history i (σ j) with ⟨a,h⟩|light|heavy
    · obtain ⟨b,s⟩ := inv.seedSub (σ i)
      rw [h] at dis ⊢
      exact seed_comparison (hv i) (ord i) hβ s dis ((inv.cap i).trans (mono i))
    · apply scaled_of_sixth (hv i) hβ
      linarith only [half_total (v i) dis,light,mono i]
    · exact exchanged_heavy (hv i) hβ dis heavy (f.2 i fixed).le
  · intro i j
    rcases inv.history i (σ j) with h|h|h
    · exact .inl h
    · exact .inr (.inl (h.trans (mul_le_mul_of_nonneg_left (mono i) (by norm_num))))
    · exact .inr (.inr (h.mono (mono i)))

def appendGood (X : Bundles n) (s : Fin n) (p : ℕ) (i : Fin n) :=
  if i = s then insert p (X i) else X i

theorem appended_invariant (hv : ∀ i g, 0 ≤ v i g) (ord : ∀ i, Antitone (v i))
    (hβ : β ∈ Set.Icc (14/15 : ℝ) 1) (inv : Invariant v β k p X) (s : Fin n)
    (source : ∀ i, ¬edge β v X i s) : Invariant v β k (p+1) (appendGood X s p) := by
  classical
  let Y := appendGood X s p
  have fresh (i : Fin n) : p ∉ X i := fun hx => (Nat.lt_irrefl p) ((inv.cover p).mp ⟨i,hx⟩)
  have earlier {i : Fin n} {x : ℕ} (hx : x ∈ X i) : x < p := (inv.cover x).mp ⟨i,hx⟩
  have includes (i : Fin n) : X i ⊆ Y i := by dsimp [Y,appendGood]; split <;> grind
  have mono (i : Fin n) := total_mono (hv i) (includes i)
  have src (i : Fin n) : threshold β (v i) (X s) ≤ total (v i) (X i) := le_of_not_gt (source i)
  have disjoint (i j : Fin n) (ne : i ≠ j) : Disjoint (Y i) (Y j) := by
    have old := Finset.disjoint_left.mp (inv.dis i j ne)
    rw [Finset.disjoint_left]
    dsimp [Y,appendGood]
    split <;> split <;> grind
  have ys : Y s = insert p (X s) := by simp [Y,appendGood]
  have oth {i : Fin n} (h : i ≠ s) : Y i = X i := if_neg h
  have least (i : Fin n) (x : ℕ) (h : x ∈ X s) := ord i (earlier h).le
  obtain ⟨a,sa⟩ := inv.seedSub s
  have non : (X s).Nonempty := ⟨a.val,sa (seed_mem.mpr (.inl rfl))⟩
  have shape (i : Fin n) := insertion_shape (fresh s) non (least i) (src i) (inv.double i)
  refine ⟨?_,disjoint,fun i => (inv.seedSub i).imp (fun _ h => h.trans (includes i)),
    fun i => (inv.cap i).trans (mono i),?_,?_,?_,?_⟩
  · intro g
    constructor
    · rintro ⟨i,h⟩
      by_cases e : i = s
      · subst i; change g ∈ Y s at h; rw [ys] at h
        rcases mem_insert.mp h with rfl|l <;> first | omega | exact (earlier l).trans (by omega)
      · change g ∈ Y i at h; rw [oth e] at h; exact (earlier h).trans (by omega)
    · intro h
      by_cases eq : g = p
      · exact ⟨s,by change g ∈ Y s; simp [ys,eq]⟩
      · obtain ⟨i,hi⟩ := (inv.cover g).mpr (by omega)
        exact ⟨i,includes i hi⟩
  · intro i
    linarith only [inv.double i,mono i,ord i (show p ≤ p+1 by omega)]
  · intro i j x hx
    change x ∈ Y j at hx
    change β * total (v i) ((Y j).erase x) ≤ total (v i) (Y i)
    by_cases e : j = s
    · subst j; rw [ys] at hx ⊢
      have er := sum_erase_add (insert p (X s)) (v i) hx
      rw [sum_insert (fresh s)] at er
      have low : v i p ≤ v i x := by rcases mem_insert.mp hx with rfl|h; rfl; exact least i x h
      have rem : total (v i) ((insert p (X s)).erase x) ≤ total (v i) (X s) := by linarith
      exact (mul_le_mul_of_nonneg_left rem (by linarith [hβ.1])).trans
        (((le_max_left _ _).trans (src i)).trans (mono i))
    · rw [oth e] at hx ⊢
      exact (inv.efx i j x hx).trans (mono i)
  · intro i j ne
    change factor β * share (v i) (Y i ∪ Y j) ≤ total (v i) (Y i)
    by_cases ej : j = s
    · subst j; rw [oth ne,ys]
      have dj : Disjoint (X i) (insert p (X s)) := by simpa only [oth ne,ys] using disjoint i s ne
      apply scaled_of_sixth (hv i) hβ
      by_cases b : total (v i) (X s) ≤ total (v i) (X i)
      case neg =>
        have lim := (min_le_iff.mp ((le_max_right _ _).trans (src i))).resolve_left b
        have lower := le_least non (least i)
        have eq := sum_insert (f := v i) (fresh s)
        linarith only [half_total (v i) dj,lim,lower,eq]
      case pos =>
        have eq := sum_insert (f := v i) (fresh s)
        refine local_efx_cut (hv i) dj (mem_insert_self p _) ?_ (by linarith only [eq,b]) ?_
        · intro x hx; rcases mem_insert.mp hx with rfl|m; rfl; exact least i x m
        · by_cases sz : 1 < (X i).card
          · obtain ⟨x,hx,y,hy,nxy⟩ := one_lt_card.mp sz
            exact .inr ⟨x,hx,y,hy,nxy,ord i (earlier hx).le,ord i (earlier hy).le⟩
          · obtain ⟨t,st⟩ := inv.seedSub i
            have non' : (X i).Nonempty := ⟨_,st (seed_mem.mpr (.inl rfl))⟩
            obtain ⟨x,hx⟩ := card_eq_one.mp (by have := non'.card_pos; omega : (X i).card = 1)
            exact .inl ⟨x,by simp [hx],by simpa [hx,total] using (show
              total (v i) (insert p (X s)) - v i p ≤ total (v i) (X i) by linarith only [eq,b])⟩
    · rw [oth ej]
      by_cases ei : i = s
      · subst i; rw [ys]
        have bounds := factor_bounds hβ
        have add := adding_own_goods (hv s) (α := factor β) (E := {p}) ⟨bounds.1,by linarith [bounds.2]⟩
          (Finset.disjoint_singleton_right.mpr (fresh s)) (inv.pmms s j ne)
        simpa only [union_singleton] using add
      · rw [oth ei]; exact inv.pmms i j ne
  · intro i j
    change (∃ a : Fin n, Y j = seed k a) ∨ total (v i) (Y j) ≤ 7/5 * total (v i) (Y i) ∨ Heavy _ (Y j) _
    by_cases ej : j = s
    · subst j; rw [ys]
      rcases shape i with l|r
      · exact .inr (.inl (by linarith only [l,mono i]))
      · exact .inr (.inr (r.mono (mono i)))
    · rw [oth ej]
      rcases inv.history i j with h|h|h
      · exact .inl h
      · exact .inr (.inl (by linarith only [h,mono i]))
      · exact .inr (.inr (h.mono (mono i)))

end

/-! ## Transporting cuts and changing item values -/

section
variable {G H : Type*} [DecidableEq G] [DecidableEq H]

theorem share_mono {v : G → ℝ} (hv : ∀ g, 0 ≤ v g) {U W : Finset G} (sub : U ⊆ W) :
    share v U ≤ share v W := by
  obtain ⟨D,h,e⟩ := share_attained v U
  exact e.le.trans ((min_le_min_left _ (total_mono hv (show U \ D ⊆ W \ D by grind))).trans
    (cut_le_share v (h.trans sub)))

theorem share_map (f : G ↪ H) (v : H → ℝ) (U : Finset G) :
    share v (U.map f) = share (v ∘ f) U := by
  have cut (D : Finset G) : min (total v (D.map f)) (total v (U.map f \ D.map f)) =
      min (total (v ∘ f) D) (total (v ∘ f) (U \ D)) := by
    simp only [← Finset.map_sdiff,total,sum_map,Function.comp_apply]
  apply le_antisymm
  · obtain ⟨D,h,e⟩ := share_attained v (U.map f)
    obtain ⟨K,sub,rfl⟩ := subset_map_iff.mp h
    exact e.le.trans ((cut K).le.trans (cut_le_share _ sub))
  · obtain ⟨D,h,e⟩ := share_attained (v ∘ f) U
    exact e.le.trans ((cut D).ge.trans (cut_le_share _ (map_subset_map.mpr h)))

/-- Compare all cuts after increasing the observer's own items and decreasing outside items. -/
theorem revalue_pair {v w : G → ℝ} {S J : Finset G} {α : ℝ}
    (dis : Disjoint S J) (up : ∀ g ∈ S, v g ≤ w g) (down : ∀ g ∈ J, w g ≤ v g)
    (ha : α ∈ Set.Icc 0 1) (old : α * share v (S ∪ J) ≤ total v S) :
    α * share w (S ∪ J) ≤ total w S := by
  classical
  let inc (g : G) := if g ∈ S then w g - v g else 0
  have non (g : G) : 0 ≤ inc g := by dsimp [inc]; split <;> simp_all
  have ds : total inc S = total w S - total v S := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun x hx => if_pos hx
  have dj : total inc J = 0 := sum_eq_zero fun g hg => if_neg (fun hs => Finset.disjoint_left.mp dis hs hg)
  have du : total inc (S ∪ J) = total inc S := by change (∑ g ∈ S ∪ J, inc g) = _; rw [sum_union dis]; change total inc S + total inc J = _; rw [dj,add_zero]
  have side (K : Finset G) (sub : K ⊆ S ∪ J) : total w K ≤ total v K + total inc S := by
    have point (g : G) (hg : g ∈ K) : w g ≤ v g + inc g := by
      by_cases h : g ∈ S
      · simp [inc,h]
      · simpa [inc,h] using down g ((mem_union.mp (sub hg)).resolve_left h)
    have t := sum_le_sum point
    rw [sum_add_distrib] at t
    exact t.trans (add_le_add le_rfl ((total_mono non sub).trans du.le))
  obtain ⟨D,sub,e⟩ := share_attained w (S ∪ J)
  have cut := cut_le_share v sub
  have gain : share w (S ∪ J) ≤ share v (S ∪ J) + total inc S := by
    rw [e]
    have h₁ := side D sub
    have h₂ := side ((S ∪ J) \ D) sdiff_subset
    grind
  have c := mul_le_mul_of_nonneg_left gain ha.1
  have d := mul_le_mul_of_nonneg_right ha.2 (total_nonneg non S)
  linarith

theorem bundle_disjoint {n m} (X : Allocation n m) {i j : Fin n} (ne : i ≠ j) :
    Disjoint (bundle X i) (bundle X j) := by
  simp only [Finset.disjoint_left,bundle,mem_filter,mem_univ,true_and]
  grind

end

/-! ## The full ordered run and removal of padding -/

section
variable {n m : ℕ}

def runInsertions [NeZero n] (v : Rows n) (hv : ∀ i g, 0 ≤ v i g) (ord : ∀ i, Antitone (v i))
    (β : ℝ) (hβ : β ∈ Set.Icc (14/15 : ℝ) 1) {k p : ℕ} (X : Bundles n)
    (inv : Invariant v β k p X) (count : ℕ) : {Y : Bundles n // Invariant v β k (p+count) Y} :=
  match count with
  | 0 => ⟨X,inv⟩
  | t+1 =>
    let z := clearCycles β v hv hβ.2 X (Invariant v β k p)
      (fun _ _ h f => rotated_invariant hv ord hβ h f) (Equiv.refl _) inv
    let Y := appendGood z.1.1 z.1.2 p
    let next := appended_invariant hv ord hβ z.2.1 z.1.2 z.2.2
    let out := runInsertions v hv ord β hβ Y next t
    ⟨out.val, by rw [show p+(t+1) = p+1+t by omega]; exact out.property⟩

def padded (V : Valuation n m) (i : Fin n) (g : ℕ) : ℝ :=
  if h : g < m then row V i ⟨g,h⟩ else 0

theorem padded_nonneg (V : Valuation n m) (i : Fin n) (g : ℕ) : 0 ≤ padded V i g := by
  unfold padded; split; exact NNReal.coe_nonneg _; rfl

theorem padded_antitone (V : Valuation n m) (ord : ∀ i, Antitone (V i)) (i : Fin n) :
    Antitone (padded V i) := by
  intro x y h
  unfold padded
  split <;> split
  · exact ord i h
  · omega
  · exact NNReal.coe_nonneg _
  · rfl

/-- Complete ordered allocation after projecting away zero padding. -/
def orderedResult [NeZero n] (V : Valuation n m) (ord : ∀ i, Antitone (V i))
    (β : ℝ) (hβ : β ∈ Set.Icc (14/15 : ℝ) 1) :
    {Z : Allocation n m // PMMS (factor β) V Z ∧ EFX β V Z} := by
  classical
  by_cases one : n = 1
  · subst n
    exact ⟨fun _ => 0,fun i j ne => (ne (Subsingleton.elim ..)).elim,
      fun i j ne => (ne (Subsingleton.elim ..)).elim⟩
  let v := padded V
  have hv := padded_nonneg V
  have order := padded_antitone V ord
  let init := initialBundles v hv order
  let start := 2*n-init.k
  let last := max m (2*n+1)
  let out := runInsertions v hv order β hβ _ (initial_invariant hv order hβ init) (last-start)
  let X := out.val
  have endpt : start + (last-start) = last := by dsimp [last,start]; omega
  have inv : Invariant v β init.k last X := endpt ▸ out.property
  have covered (g : Fin m) := (inv.cover g.val).mpr (lt_of_lt_of_le g.isLt (le_max_left ..))
  let Z (g : Fin m) := (covered g).choose
  have owns (g : Fin m) (i : Fin n) : Z g = i ↔ g.val ∈ X i := by
    have h : g.val ∈ X (Z g) := (covered g).choose_spec
    constructor
    · rintro rfl; exact h
    · intro hi
      by_contra ne
      exact Finset.disjoint_left.mp (inv.dis _ _ ne) h hi
  let f : Fin m ↪ ℕ := Fin.valEmbedding
  have mapped (i : Fin n) : (bundle Z i).map f = (X i).filter (· < m) := by
    ext g
    simp only [mem_map,bundle,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨x,h,rfl⟩; exact ⟨(owns _ _).mp h,x.isLt⟩
    · rintro ⟨h,l⟩; exact ⟨⟨g,l⟩,(owns _ _).mpr h,rfl⟩
  have sub (i : Fin n) : (bundle Z i).map f ⊆ X i := mapped i ▸ filter_subset ..
  have vr (i : Fin n) : v i ∘ f = row V i := by funext x; simp [v,padded,f]
  have own (i : Fin n) : total (row V i) (bundle Z i) = total (v i) (X i) := by
    calc
      _ = total (v i) ((bundle Z i).map f) := by simp only [total,sum_map,← vr]; rfl
      _ = _ := by
        rw [mapped]
        apply sum_subset (filter_subset ..)
        intro x hx h
        have no : ¬ x < m := fun l => h (mem_filter.mpr ⟨hx,l⟩)
        simp [v,padded,no]
  refine ⟨Z,?_,?_⟩
  · intro i j ne
    have sh : share (row V i) (bundle Z i ∪ bundle Z j) ≤ share (v i) (X i ∪ X j) := by
      rw [← vr,← share_map,map_union]
      exact share_mono (hv i) (union_subset_union (sub i) (sub j))
    rw [own]
    exact (mul_le_mul_of_nonneg_left sh (factor_bounds hβ).1).trans (inv.pmms i j ne.symm)
  · intro i j _ h hh
    have nh : f h ∈ X j := sub j (mem_map.mpr ⟨h,hh,rfl⟩)
    have rem : ((bundle Z j).erase h).map f ⊆ (X j).erase (f h) := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      exact mem_erase.mpr ⟨f.injective.ne (mem_erase.mp hy).1,
        sub j (mem_map.mpr ⟨y,(mem_erase.mp hy).2,rfl⟩)⟩
    have le := total_mono (hv i) rem
    change total (v i) (((bundle Z j).erase h).map f) ≤ total (v i) ((X j).erase (f h)) at le
    have lemmaMap (K : Finset (Fin m)) : total (v i) (K.map f) = total (row V i) K := by
      rw [← vr]; exact sum_map ..
    rw [lemmaMap] at le
    rw [own]
    exact (mul_le_mul_of_nonneg_left le
      (by linarith [hβ.1])).trans (inv.efx i j _ nh)

end

/-! ## Picking real goods and matching the complement -/

section
variable {n m : ℕ}

/-- Tuple.sort orders its graph lexicographically by value, then original index. -/
def rankOrder (V : Valuation n m) (i : Fin n) : Equiv.Perm (Fin m) :=
  Tuple.sort (fun g => OrderDual.toDual (V i g))
def orderedValues (V : Valuation n m) : Valuation n m := fun i p => V i (rankOrder V i p)
theorem ordered_antitone (V : Valuation n m) (i : Fin n) : Antitone (orderedValues V i) :=
  Tuple.monotone_sort (fun g => OrderDual.toDual (V i g))

theorem top_remaining (σ : Equiv.Perm (Fin m)) (p : Fin m) : ∃ q ≥ p, σ q ≤ p := by
  classical
  by_contra! no
  have sub : (Iic p).map σ.symm.toEmbedding ⊆ Iio p := by
    intro j hj
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hj
    apply mem_Iio.mpr
    by_contra! h
    have z := no _ h
    simp only [Equiv.toEmbedding_apply,Equiv.apply_symm_apply] at z
    exact z.not_ge (mem_Iic.mp ha)
  have := card_le_card sub
  simp at this

/-- At position p swap the favorite remaining good into the pth slot of the picking permutation. -/
def pickPrefix (V : Valuation n m) (Z : Allocation n m) (t : ℕ) :
    {π : Equiv.Perm (Fin m) // ∀ p : Fin m, p.val < t → (rankOrder V (Z p)).symm (π p) ≤ p} := by
  classical
  induction t with
  | zero => exact ⟨Equiv.refl _,fun _ h => by omega⟩
  | succ k ih =>
    let π := ih.val
    by_cases hk : k < m
    · let p : Fin m := ⟨k,hk⟩
      let rank := π.trans (rankOrder V (Z p)).symm
      let best := exists_min_image (Ici p) rank (show (Ici p).Nonempty from ⟨p,mem_Ici.mpr le_rfl⟩)
      let j := best.choose
      have pj : p ≤ j := mem_Ici.mp best.choose_spec.1
      have hj : rank j ≤ p := by
        obtain ⟨r,pr,hr⟩ := top_remaining rank p
        exact (best.choose_spec.2 r (mem_Ici.mpr pr)).trans hr
      refine ⟨(Equiv.swap p j).trans π,?_⟩
      intro q h
      by_cases eq : q = p
      · subst q; simp only [Equiv.trans_apply,Equiv.swap_apply_left]; exact hj
      · have qk : q.val < k := by have : q.val ≠ k := fun e => eq (Fin.ext e); omega
        have qj : q ≠ j := fun e => by subst q; exact (not_le_of_gt qk) pj
        simpa only [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne eq qj] using ih.2 q qk
    · exact ⟨π,fun q _ => ih.2 q (by have := q.isLt; omega)⟩

/-- The first t owned positions already name their picked ranks. Outside replacements
are weakly later in the observer's ranking. Positions at or after t are untouched. -/
structure MatchingPrefix (owns : Fin m → Prop) (target : Equiv.Perm (Fin m)) (t : ℕ)
    (σ : Equiv.Perm (Fin m)) : Prop where
  fixed : ∀ q : Fin m, t ≤ q.val → σ q = q
  own : ∀ q : Fin m, q.val < t → owns q → σ q = target q
  outside : ∀ q : Fin m, q.val < t → ¬owns q → q ≤ σ q

def matchPrefix (owns : Fin m → Prop) (target : Equiv.Perm (Fin m))
    (early : ∀ p, owns p → target p ≤ p) (t : ℕ) :
    {σ : Equiv.Perm (Fin m) // MatchingPrefix owns target t σ} := by
  classical
  induction t with
  | zero => exact ⟨Equiv.refl _,fun _ _ => rfl,fun _ h => by omega,fun _ h => by omega⟩
  | succ k ih =>
    let σ := ih.val
    have inv : MatchingPrefix owns target k σ := ih.2
    by_cases yes : ∃ p : Fin m, p.val = k ∧ owns p
    · let p := yes.choose
      have pk : p.val = k := yes.choose_spec.1
      have op : owns p := yes.choose_spec.2
      let j := σ.symm (target p)
      have ej : σ j = target p := σ.apply_symm_apply _
      have jp : j ≤ p := by
        by_contra! no
        have f := inv.fixed j (by omega)
        rw [f] at ej
        exact no.not_ge (ej ▸ early p op)
      have samep := inv.fixed p pk.ge
      have prev {q : Fin m} (h : q.val < k) (o : owns q) : q ≠ j := by
        intro eq
        have e : target q = target p := (inv.own q h o).symm.trans (eq ▸ ej)
        have := congrArg Fin.val (target.injective e)
        omega
      refine ⟨(Equiv.swap p j).trans σ,?_,?_,?_⟩
      · intro q h
        have a : q ≠ p := by intro e; subst q; omega
        have b : q ≠ j := by intro e; subst q; change j.val ≤ p.val at jp; omega
        simpa only [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne a b] using inv.fixed q (by omega)
      · intro q h own
        by_cases eq : q = p
        · subst q; simpa only [Equiv.trans_apply,Equiv.swap_apply_left] using ej
        · have l : q.val < k := by have ne := Fin.val_ne_of_ne eq; omega
          simpa only [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne eq (prev l own)] using inv.own q l own
      · intro q h outside
        have ne : q ≠ p := fun e => outside (e ▸ op)
        by_cases eq : q = j
        · subst q; simpa only [Equiv.trans_apply,Equiv.swap_apply_right,samep] using jp
        · have l : q.val < k := by have ne' := Fin.val_ne_of_ne ne; omega
          simpa only [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne ne eq] using inv.outside q l outside
    · refine ⟨σ,fun q h => inv.fixed q (by omega),?_,?_⟩
      · intro q h own
        exact inv.own q (by by_contra! l; exact yes ⟨q,by omega,own⟩) own
      · intro q h outside
        by_cases l : q.val < k
        · exact inv.outside q l outside
        · rw [inv.fixed q (by omega)]

/-- Sort the replacements of outside positions in the observer's ranking, leaving
every own pick in place. The existing matching supplies the prefix-count inequality. -/
def sortOutside (S : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) (lower : ∀ x ∈ S, x ≤ σ x) :
    {τ : Equiv.Perm (Fin m) // (∀ x ∉ S, τ x = σ x) ∧ (∀ x ∈ S, x ≤ τ x) ∧
      MonotoneOn τ (S : Set (Fin m))} := by
  classical
  let a := S.orderIsoOfFin rfl
  let vals (j : Fin S.card) := σ (a j)
  let sorted := Tuple.sort vals
  let shuffle := (a.symm.toEquiv.trans sorted).trans a.toEquiv
  let τ := (Equiv.Perm.ofSubtype (p := fun x => x ∈ S) shuffle).trans σ
  have atRank (j : Fin S.card) : τ (a j) = vals (sorted j) := by
    change σ (Equiv.Perm.ofSubtype shuffle (a j).val) = _
    rw [Equiv.Perm.ofSubtype_apply_coe]
    simp [shuffle,vals]
  refine ⟨τ,fun x hx => ?_,?_,?_⟩
  · change σ (Equiv.Perm.ofSubtype shuffle x) = _
    rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hx]
  · intro x hx
    obtain ⟨j,hj⟩ := a.surjective ⟨x,hx⟩
    have eq : (a j).val = x := congrArg Subtype.val hj
    rw [← eq,atRank]
    obtain ⟨q,jq,qs⟩ := top_remaining sorted.symm j
    have s := Tuple.monotone_sort vals qs
    change vals (sorted (sorted.symm q)) ≤ vals (sorted j) at s
    rw [sorted.apply_symm_apply] at s
    exact (show (a j).val ≤ (a q).val from a.monotone jq).trans ((lower _ (a q).property).trans s)
  · intro x hx y hy hxy
    let j := a.symm ⟨x,hx⟩
    let l := a.symm ⟨y,hy⟩
    have ex : (a j).val = x := congrArg Subtype.val (a.apply_symm_apply _)
    have ey : (a l).val = y := congrArg Subtype.val (a.apply_symm_apply _)
    rw [← ex,← ey,atRank,atRank]
    exact Tuple.monotone_sort vals (a.symm.monotone (show (⟨x,hx⟩ : S) ≤ ⟨y,hy⟩ from hxy))

structure Replacement (V : Valuation n m) (Z : Allocation n m) (π : Equiv.Perm (Fin m)) (i : Fin n) where
  perm : Equiv.Perm (Fin m)
  sameOwn : ∀ p, Z p = i → perm p = π p
  up : ∀ p, Z p = i → orderedValues V i p ≤ V i (perm p)
  down : ∀ p, Z p ≠ i → V i (perm p) ≤ orderedValues V i p

def replacement (V : Valuation n m) (Z : Allocation n m) (i : Fin n) :
    Replacement V Z (pickPrefix V Z m).val i := by
  let picks := pickPrefix V Z m
  let e := rankOrder V i
  let target := picks.val.trans e.symm
  have early (p : Fin m) (h : Z p = i) : target p ≤ p := by
    have b := picks.property p p.isLt
    rwa [h] at b
  let matching := matchPrefix (fun p => Z p = i) target early m
  let outside := (bundle Z i)ᶜ
  have out (p : Fin m) : p ∈ outside ↔ Z p ≠ i := by simp [outside,bundle]
  let sorted := sortOutside outside matching.val (fun p hp => matching.property.outside p p.isLt ((out p).mp hp))
  have fix (p : Fin m) (h : Z p = i) := sorted.property.1 p (fun hp => (out p).mp hp h)
  refine ⟨sorted.val.trans e,?_,?_,?_⟩
  · intro p own
    rw [Equiv.trans_apply,fix p own,matching.property.own p p.isLt own]
    exact e.apply_symm_apply _
  · intro p own
    apply ordered_antitone V i
    exact (fix p own).le.trans ((matching.property.own p p.isLt own).le.trans (early p own))
  · intro p h
    exact ordered_antitone V i (sorted.property.2.1 p ((out p).mpr h))

end

/-! ## Simultaneous epistemic fairness -/

section
variable {n m : ℕ}

def renamed (Z : Allocation n m) (e : Equiv.Perm (Fin m)) : Allocation n m := Z ∘ e.symm

theorem mem_bundle {X : Allocation n m} {i : Fin n} {g : Fin m} :
    g ∈ bundle X i ↔ X g = i := by
  exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

theorem renamed_bundle (Z : Allocation n m) (e : Equiv.Perm (Fin m)) (i : Fin n) :
    bundle (renamed Z e) i = (bundle Z i).map e.toEmbedding := by
  ext x
  rw [mem_bundle,mem_map]
  exact ⟨fun h => ⟨e.symm x,mem_bundle.mpr h,e.apply_symm_apply x⟩,
    by rintro ⟨p,h,rfl⟩; change Z (e.symm (e p)) = i; rw [e.symm_apply_apply]; exact mem_bundle.mp h⟩

structure Output (n m : ℕ) where
  allocation : Allocation n m
  witness : Fin n → Allocation n m

def recover (V : Valuation n m) (Z : Allocation n m) : Output n m :=
  ⟨renamed Z (pickPrefix V Z m).val,fun i => renamed Z (replacement V Z i).perm⟩

def Certified (α β : ℝ) (V : Valuation n m) (out : Output n m) :=
  ∀ i, bundle (out.witness i) i = bundle out.allocation i ∧
    pmmsAt α V (out.witness i) i ∧ efxAt β V (out.witness i) i

theorem recover_certified {α β : ℝ} (V : Valuation n m) (Z : Allocation n m)
    (ha : α ∈ Set.Icc 0 1) (hb : 0 ≤ β)
    (pm : PMMS α (orderedValues V) Z) (ef : EFX β (orderedValues V) Z) :
    Certified α β V (recover V Z) := by
  intro i
  let cert := replacement V Z i
  let e := cert.perm
  let π := (pickPrefix V Z m).val
  let v := row (orderedValues V) i
  let w := row V i ∘ e
  have up (g : Fin m) (hg : g ∈ bundle Z i) : v g ≤ w g := cert.up g (mem_filter.mp hg).2
  have down (j : Fin n) (ne : j ≠ i) (g : Fin m) (hg : g ∈ bundle Z j) : w g ≤ v g :=
    cert.down g (fun h => ne (((mem_filter.mp hg).2).symm.trans h))
  have valmap (S : Finset (Fin m)) : total (row V i) (S.map e.toEmbedding) = total w S :=
    sum_map ..
  change bundle (renamed Z e) i = bundle (renamed Z π) i ∧
    pmmsAt α V (renamed Z e) i ∧ efxAt β V (renamed Z e) i
  refine ⟨?_,?_,?_⟩
  · rw [renamed_bundle,renamed_bundle]
    ext g
    simp only [mem_map,Equiv.toEmbedding_apply]
    exact ⟨by rintro ⟨p,h,rfl⟩; exact ⟨p,h,(cert.sameOwn p (mem_filter.mp h).2).symm⟩,
      by rintro ⟨p,h,rfl⟩; exact ⟨p,h,cert.sameOwn p (mem_filter.mp h).2⟩⟩
  · intro j ne
    rw [renamed_bundle,renamed_bundle,← map_union,valmap,share_map]
    exact revalue_pair (bundle_disjoint Z ne.symm) up (down j ne) ha (pm i j ne)
  · intro j ne h hh
    rw [renamed_bundle] at hh
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hh
    rw [renamed_bundle,renamed_bundle,← map_erase,valmap,valmap]
    exact (mul_le_mul_of_nonneg_left (sum_le_sum (fun g hg => down j ne g (mem_erase.mp hg).2)) hb).trans
      ((ef i j ne p hp).trans (sum_le_sum up))

/-- Sort individual rows, run the ordered algorithm, then pick actual goods and build
one complete witnessing partition per observer. The finite choices permit any valid cycle,
source and initialization assignment. -/
def algorithm [NeZero n] (V : Valuation n m) (β : ℝ) (hβ : β ∈ Set.Icc (14/15 : ℝ) 1) :
    Output n m :=
  recover V (orderedResult (orderedValues V) (ordered_antitone V) β hβ).val

theorem algorithm_certified [NeZero n] (V : Valuation n m) (β : ℝ) (hβ : β ∈ Set.Icc (14/15 : ℝ) 1) :
    Certified (4 / (2 + 3 * β)) β V (algorithm V β hβ) := by
  let out := orderedResult (orderedValues V) (ordered_antitone V) β hβ
  have ha := factor_bounds hβ
  exact recover_certified (α := factor β) V out.val ⟨ha.1,by linarith [ha.2]⟩ (by linarith [hβ.1]) out.2.1 out.2.2

theorem end_to_end [NeZero n] (V : Valuation n m) (β : ℝ) (hβ : β ∈ Set.Icc (14/15 : ℝ) 1) :
    isAlphaEPMMS (4 / (2 + 3 * β)) V (algorithm V β hβ).allocation ∧
    isBetaEpistemicEFX β V (algorithm V β hβ).allocation := by
  have c := algorithm_certified V β hβ
  exact ⟨fun i => ⟨_,(c i).1,(c i).2.1⟩,fun i => ⟨_,(c i).1,(c i).2.2⟩⟩

theorem general_additive_goods [NeZero n] (V : Valuation n m) :
    Certified (5/6) (14/15) V (algorithm V (14/15) (by constructor <;> norm_num)) := by
  convert algorithm_certified V (14/15) (by constructor <;> norm_num) using 1; norm_num

end

/-! ## Complete ownership and arbitrary common rankings -/

section
variable {n m : ℕ}

theorem complete_allocation (X : Allocation n m) (g : Fin m) : ∃! i, g ∈ bundle X i :=
  ⟨X g,mem_bundle.mpr rfl,fun _ h => (mem_bundle.mp h).symm⟩

/-- Use any supplied common ranking, then put the actual item labels back. -/
def commonRanking [NeZero n] (V : Valuation n m) (e : Equiv.Perm (Fin m))
    (ord : ∀ i, Antitone (V i ∘ e)) (β : ℝ) (hβ : β ∈ Set.Icc (14/15 : ℝ) 1) :
    {X : Allocation n m // PMMS (4/(2+3*β)) V X ∧ EFX β V X} := by
  let W : Valuation n m := fun i => V i ∘ e
  let z := orderedResult W ord β hβ
  refine ⟨renamed z.val e,?_,?_⟩
  · intro i j ne
    rw [renamed_bundle,renamed_bundle,← map_union,share_map,total,sum_map]
    exact z.2.1 i j ne
  · intro i j ne h hh
    rw [renamed_bundle] at hh
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hh
    rw [renamed_bundle,renamed_bundle,← map_erase]
    simp only [total,sum_map]; exact z.2.2 i j ne x hx

end

/-! ## The strictly ranked 13-good instance -/

section
namespace Thirteen

/-- Rows and owners are in the column order of the paper's 13-good table. -/
def weights : Fin 3 → Fin 13 → ℕ := ![
  ![138661,125675,119176,97518,88820,87768,87761,87754,87747,40090,19516,10817,8699],
  ![131921,129821,117678,107638,102384,86539,86532,86525,86518,42225,11086,9007,2124],
  ![135791,129484,113676,108412,99995,85280,85273,85266,85259,40004,15779,13662,2117]]
def profile : Valuation 3 13 := fun i g => (weights i g : NNReal)
def winner : Allocation 3 13 := ![0,1,1,2,2,2,1,0,0,2,0,0,1]
def optimum : ℝ := 333691/334720

theorem strict_common_order (i : Fin 3) : StrictAnti (profile i) := by
  have natOrder : ∀ a : Fin 3, ∀ g h : Fin 13, g < h → weights a h < weights a g := by decide
  intro x y xy
  change (weights i y : NNReal) < (weights i x : NNReal)
  exact_mod_cast natOrder i x y xy

def natShare (i : Fin 3) (U : Finset (Fin 13)) := U.powerset.sup fun D =>
  min (∑ g ∈ D, weights i g) (∑ g ∈ U \ D, weights i g)

theorem real_total (i : Fin 3) (U : Finset (Fin 13)) :
    total (row profile i) U = (∑ g ∈ U, weights i g : ℕ) := by simp [total,profile,row]
theorem real_share (i : Fin 3) (U : Finset (Fin 13)) :
    share (row profile i) U = (natShare i U : ℝ) := by
  apply le_antisymm
  · obtain ⟨D,sub,e⟩ := share_attained (row profile i) U
    rw [e,real_total,real_total]
    exact_mod_cast (Finset.le_sup (s := U.powerset) (f := fun A =>
      min (∑ g ∈ A,weights i g) (∑ g ∈ U \ A, weights i g)) (mem_powerset.mpr sub))
  · have eq : natShare i U = U.powerset.sup' ⟨∅,by simp⟩ (fun A =>
        min (∑ g ∈ A,weights i g) (∑ g ∈ U \ A, weights i g)) := (sup'_eq_sup ..).symm
    obtain ⟨D,hd,e⟩ := exists_mem_eq_sup' (s := U.powerset) ⟨∅,by simp⟩
      (fun A => min (∑ g ∈ A,weights i g) (∑ g ∈ U \ A, weights i g))
    have le := cut_le_share (row profile i) (mem_powerset.mp hd)
    rw [real_total,real_total] at le
    simpa only [eq,e,Nat.cast_min] using le

def ownTable : Fin 3 → ℕ := ![344495,336155,333691]
def shareTable : Fin 3 → Fin 3 → ℕ := ![![0,342391,326066],![327195,0,336162],![334720,330557,0]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem winning_table : (∀ i, ∑ g ∈ bundle winner i, weights i g = ownTable i) ∧
    ∀ i j, j ≠ i → natShare i (bundle winner i ∪ bundle winner j) = shareTable i j := by
  decide +kernel

theorem winning_score (α : ℝ) : PMMS α profile winner ↔ α ≤ optimum := by
  have own (i) := (real_total i (bundle winner i)).trans (congrArg Nat.cast (winning_table.1 i))
  have sh (i j) (ne : j ≠ i) := (real_share i (bundle winner i ∪ bundle winner j)).trans
    (congrArg Nat.cast (winning_table.2 i j ne))
  constructor
  · intro h
    have b := h 2 0 (by decide)
    rw [own,sh _ _ (by decide)] at b
    change α * ((334720 : ℕ) : ℝ) ≤ ((333691 : ℕ) : ℝ) at b
    norm_num [optimum] at b ⊢
    linarith
  · intro h i j ne
    rw [own,sh i j ne]
    have comp := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) (shareTable i j))
    apply comp.trans
    fin_cases i <;> fin_cases j <;> first | contradiction | norm_num [ownTable,shareTable,optimum]

end Thirteen
end

/-! ## Soundness of pruning partial allocations -/

section
namespace Thirteen

def goods (u : ℕ) : Finset (Fin 13) := univ.filter fun g => u.testBit g.val

theorem goods_or (a b : ℕ) : goods (a ||| b) = goods a ∪ goods b := by
  ext; simp [goods,Nat.testBit_or]
theorem goods_and (a b : ℕ) : goods (a &&& b) = goods a ∩ goods b := by
  ext; simp [goods,Nat.testBit_and]
theorem goods_flip (b : ℕ) : goods (8191 ^^^ b) = (goods b)ᶜ := by
  ext g
  have h : (8191 : ℕ).testBit g.val = true := by
    change (2^13-1 : ℕ).testBit g.val = true
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true g.isLt
  simp [goods,Nat.testBit_xor,h]

def remaining (d : ℕ) := 8191 ^^^ (2^d-1)
theorem remaining_mem (d : ℕ) (g : Fin 13) : g ∈ goods (remaining d) ↔ d ≤ g.val := by
  rw [remaining,goods_flip]; simp [goods,Nat.testBit_two_pow_sub_one]

def contribution (i : Fin 3) (u : ℕ) (g : Fin 13) := if u.testBit g.val then weights i g else 0
/-- Straight-line evaluation of the thirteen bits, used by the kernel certificate checker. -/
def maskValue (i : Fin 3) (u : ℕ) :=
  let c := contribution i u
  c 0 + (c 1 + (c 2 + (c 3 + (c 4 + (c 5 + (c 6 + (c 7 + (c 8 + (c 9 + (c 10 + (c 11 + c 12)))))))))))

theorem maskValue_eq (i : Fin 3) (u : ℕ) : maskValue i u = ∑ g ∈ goods u, weights i g := by
  simp only [goods,sum_filter,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl

theorem improve_pair {G : Type*} [DecidableEq G] {v : G → ℝ} (hv : ∀ x, 0 ≤ v x)
    {α : ℝ} (ha : α ∈ Set.Icc 0 1) {S J T K : Finset G} (up : S ⊆ T) (down : K ⊆ J)
    (pm : α * share v (S ∪ J) ≤ total v S) : α * share v (T ∪ K) ≤ total v T := by
  have prev := (mul_le_mul_of_nonneg_left (share_mono hv (union_subset_union Subset.rfl down)) ha.1).trans pm
  have dis : Disjoint S (T \ S) := by rw [Finset.disjoint_left]; grind
  simpa only [union_sdiff_of_subset up] using adding_own_goods hv ha dis prev

structure Masks where
  a : ℕ
  b : ℕ
  c : ℕ
def Masks.get (s : Masks) : Fin 3 → ℕ := ![s.a,s.b,s.c]
def Masks.add (s : Masks) (bit : ℕ) (i : Fin 3) : Masks :=
  ⟨if i = 0 then s.a ||| bit else s.a, if i = 1 then s.b ||| bit else s.b,
   if i = 2 then s.c ||| bit else s.c⟩
theorem Masks.add_get (s : Masks) (bit : ℕ) (i j : Fin 3) :
    (s.add bit i).get j = if i = j then s.get j ||| bit else s.get j := by
  fin_cases i <;> fin_cases j <;> rfl

def agrees (X : Allocation 3 13) (d : ℕ) (s : Masks) :=
  ∀ i g, g ∈ goods (s.get i) ↔ g.val < d ∧ X g = i

theorem agrees_next {X : Allocation 3 13} {d : ℕ} {s : Masks} (h : agrees X d s) (hd : d < 13) :
    agrees X (d+1) (s.add (2^d) (X ⟨d,hd⟩)) := by
  intro i g
  rw [Masks.add_get]
  split <;> rename_i e
  · rw [goods_or,mem_union,h]
    have bit : g ∈ goods (2^d) ↔ g.val = d := by simp [goods,Nat.testBit_two_pow,eq_comm]
    rw [bit]
    have : g.val = d → X g = i := fun hz => (congrArg X (Fin.ext hz)).trans e
    grind
  · rw [h]
    have : g.val = d → X g ≠ i := fun hz => (congrArg X (show g = ⟨d,hd⟩ from Fin.ext hz)) ▸ e
    omega

def rejects (d : ℕ) (s : Masks) (i j : Fin 3) (cut : ℕ) : Bool :=
  let t := s.get i ||| remaining d
  let u := t ||| s.get j
  decide (i ≠ j ∧ maskValue i t * 334720 <
    333691 * min (maskValue i (u &&& cut)) (maskValue i (u &&& (8191 ^^^ cut))))

theorem rejection_sound {X : Allocation 3 13} {d : ℕ} {s : Masks} (consistent : agrees X d s)
    (pm : PMMS optimum profile X) (i j : Fin 3) (c : ℕ) : rejects d s i j c = false := by
  let t := s.get i ||| remaining d
  let u := t ||| s.get j
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨ne,lt⟩ := of_decide_eq_true bad
  have up : bundle X i ⊆ goods t := by
    intro g hg
    rw [goods_or,mem_union,consistent,remaining_mem]
    have := mem_bundle.mp hg
    omega
  have down : goods (s.get j) ⊆ bundle X j := fun g hg => mem_bundle.mpr ((consistent j g).mp hg).2
  have fair := improve_pair (v := row profile i) (fun _ => NNReal.coe_nonneg _)
    (α := optimum) (by constructor <;> norm_num [optimum]) up down (pm i j ne.symm)
  have left : goods (u &&& c) ⊆ goods u := goods_and .. ▸ inter_subset_left
  have right : goods u \ goods (u &&& c) = goods (u &&& (8191 ^^^ c)) := by
    rw [goods_and,goods_and,goods_flip]; ext; simp
  have cut := cut_le_share (row profile i) left
  rw [right,real_total,real_total,← maskValue_eq,← maskValue_eq] at cut
  rw [← goods_or,real_total,← maskValue_eq] at fair
  have l : ((maskValue i t : ℕ) : ℝ) * 334720 <
      333691 * min ((maskValue i (u &&& c) : ℕ) : ℝ) ((maskValue i (u &&& (8191 ^^^ c)) : ℕ) : ℝ) := by
    exact_mod_cast lt
  change optimum * share (row profile i) (goods u) ≤ (maskValue i t : ℝ) at fair
  unfold optimum at fair
  linarith only [l,cut,fair]

inductive Certificate where
  | branch (left middle right : Certificate)
  | cut (observer rival : Fin 3) (side : ℕ)
  | winnerLeaf

def check : Certificate → ℕ → Masks → Bool
  | .branch l m r,d,s => d < 13 && check l (d+1) (s.add (2^d) 0) &&
      check m (d+1) (s.add (2^d) 1) && check r (d+1) (s.add (2^d) 2)
  | .cut i j c,d,s => rejects d s i j c
  | .winnerLeaf,d,s => d = 13 && s.a = 3457 && s.b = 4166 && s.c = 568

theorem winner_masks : ∀ (i : Fin 3) (g : Fin 13),
    (![3457,4166,568] i : ℕ).testBit g.val = true ↔ winner g = i := by decide

theorem checked_tree_sound (tree : Certificate) {X : Allocation 3 13} (pm : PMMS optimum profile X)
    {d : ℕ} {s : Masks} (cs : agrees X d s) (ok : check tree d s = true) : X = winner := by
  induction tree generalizing d s with
  | cut i j c => exact (Bool.noConfusion ((rejection_sound cs pm i j c).symm.trans ok))
  | winnerLeaf =>
    obtain ⟨⟨⟨hd,a⟩,b⟩,c⟩ := (by simpa only [check,Bool.and_eq_true,decide_eq_true_eq] using ok :
      ((d = 13 ∧ s.a = 3457) ∧ s.b = 4166) ∧ s.c = 568)
    funext g
    have mem := (cs (X g) g).mpr ⟨hd ▸ g.isLt,rfl⟩
    have bit := (mem_filter.mp mem).2
    simp only [Masks.get,a,b,c] at bit
    exact ((winner_masks _ _).mp bit).symm
  | branch l m r il im ir =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨hd,hl⟩,hm⟩,hr⟩ := ok
    have next := agrees_next cs hd
    generalize hi : X ⟨d,hd⟩ = i at next
    fin_cases i
    · exact il next hl
    · exact im next hm
    · exact ir next hr

end Thirteen
end

/-! ## The checked impossibility certificate -/

section
namespace Thirteen

/- The elaborator finds candidate cut masks. The resulting data are untrusted:
the kernel checks every pruning inequality and all three children of every branch. -/
private meta def cutTable (values : Array ℕ) : Array ℕ := Id.run do
  let mut table := #[]
  for u in [:8192] do
    let free := u &&& (u-1)
    let mut s := free
    let mut best := 0
    let mut score := 0
    let all := values.getD u 0
    for _ in [:free+1] do
      let left := values.getD s 0
      let value := min left (all-left)
      if score < value then
        score := value
        best := s
      if s == 0 then break
      s := (s-1) &&& free
    table := table.push best
  return table

/-- Preorder with a one-bit branch tag and two 20-bit child lengths. Decoding is
fuel-bounded. An incomplete tree still has to pass the ordinary leaf checks. -/
def decodeTree (fuel code : ℕ) : Certificate :=
  match fuel with
  | 0 => .winnerLeaf
  | f+1 =>
    if code % 2 = 1 then
      let l := (code >>> 1) % 2^20
      let m := (code >>> 21) % 2^20
      let data := code >>> 41
      .branch (decodeTree f (data % (1 <<< l))) (decodeTree f ((data >>> l) % (1 <<< m)))
        (decodeTree f (data >>> (l+m)))
    else if code = 0 then .winnerLeaf
    else
      let payload := code / 2 - 1
      .cut (Fin.ofNat 3 (payload / 8192 / 3)) (Fin.ofNat 3 (payload / 8192)) (payload % 8192)

private meta partial def packTree (values cuts : Array (Array ℕ)) (fuel d : ℕ) (s : Masks) :
    ℕ := Id.run do
  let agents : Array (Fin 3) := #[0,1,2]
  for i in agents do
    let val := values.getD i.val #[]
    let own := s.get i ||| remaining d
    for j in agents do
      if i != j then
        let u := own ||| s.get j
        let cut := (cuts.getD i.val #[]).getD u 0
        let a := val.getD cut 0
        let b := val.getD u 0 - a
        if val.getD own 0 * 334720 < 333691 * min a b then
          return 2 * (1 + (i.val*3+j.val)*8192 + cut)
  match fuel with
  | 0 => return 0
  | t+1 =>
    let child := fun i => packTree values cuts t (d+1) (s.add (2^d) i)
    let l := child 0
    let m := child 1
    let r := child 2
    let nl := l.log2 + 1
    let nm := m.log2 + 1
    let data := l ||| (m <<< nl) ||| (r <<< (nl+nm))
    return 1 ||| (nl <<< 1) ||| (nm <<< 21) ||| (data <<< 41)

/-- Keep four levels explicit. Each of the 81 independent subtrees is a small
packed numeral, so kernel conversion can release its working memory between blocks. -/
private meta def packBlocks (values cuts : Array (Array ℕ)) (levels d : ℕ) (s : Masks) : Lean.Expr :=
  match levels with
  | 0 => Lean.mkApp2 (Lean.mkConst ``decodeTree) (Lean.mkNatLit (14-d))
      (Lean.mkNatLit (packTree values cuts (13-d) d s))
  | t+1 =>
    let child := fun i => packBlocks values cuts t (d+1) (s.add (2^d) i)
    Lean.mkApp3 (Lean.mkConst ``Certificate.branch) (child 0) (child 1) (child 2)

elab "thirteenGoodCertificate" : term => do
  let values := (#[0,1,2] : Array (Fin 3)).map fun i =>
    Array.ofFn (n := 8192) (fun u => maskValue i u.val)
  return packBlocks values (values.map cutTable) 4 0 ⟨0,0,0⟩

set_option maxHeartbeats 0 in
def enumerationCertificate : Certificate := thirteenGoodCertificate

theorem branch_checked {d : ℕ} {s : Masks} {l m r : Certificate} (hd : d < 13)
    (hl : check l (d+1) (s.add (2^d) 0) = true)
    (hm : check m (d+1) (s.add (2^d) 1) = true)
    (hr : check r (d+1) (s.add (2^d) 2) = true) :
    check (.branch l m r) d s = true := by simp [check,hd,hl,hm,hr]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem certificate_valid : check enumerationCertificate 0 ⟨0,0,0⟩ = true := by
  unfold enumerationCertificate
  iterate 4 (all_goals apply branch_checked (by decide))
  all_goals as_aux_lemma => decide +kernel

theorem unique_optimum {X : Allocation 3 13} (h : PMMS optimum profile X) : X = winner := by
  apply checked_tree_sound enumerationCertificate h _ certificate_valid
  intro i g
  fin_cases i <;> simp [Masks.get,goods]

theorem optimal_pmms_factor {α : ℝ} {X : Allocation 3 13} (h : PMMS α profile X) : α ≤ optimum := by
  by_contra! gt
  have lower : PMMS optimum profile X := by
    intro i j ne
    obtain ⟨D,_,e⟩ := share_attained (row profile i) (bundle X i ∪ bundle X j)
    have pos : 0 ≤ share (row profile i) (bundle X i ∪ bundle X j) :=
      e ▸ le_min (total_nonneg (fun _ => NNReal.coe_nonneg _) _) (total_nonneg (fun _ => NNReal.coe_nonneg _) _)
    exact (mul_le_mul_of_nonneg_right gt.le pos).trans (h i j ne)
  exact gt.not_ge ((winning_score α).mp (unique_optimum lower ▸ h))

theorem no_exact_pmms (X : Allocation 3 13) : ¬PMMS 1 profile X := by
  intro h
  have := optimal_pmms_factor h
  norm_num [optimum] at this

end Thirteen
end

end

#print axioms total_nonneg
#print axioms total_mono
#print axioms item_le
#print axioms share_attained
#print axioms cut_le_share
#print axioms Cut.own_sum
#print axioms Cut.rival_sum
#print axioms Cut.sum_sides
#print axioms optimal_cut
#print axioms half_total
#print axioms share_add_le
#print axioms adding_own_goods
#print axioms pair_le
#print axioms Cut.meet
#print axioms local_efx_cut
#print axioms factor_bounds
#print axioms least_le
#print axioms le_least
#print axioms threshold_le
#print axioms scaled_of_sixth
#print axioms Heavy.mono
#print axioms insertion_shape
#print axioms exchanged_heavy
#print axioms source_of_no_cycle
#print axioms rotated_values
#print axioms fewer_debts
#print axioms debts_bound
#print axioms rotation_bound
#print axioms seed_mem
#print axioms feasible_last
#print axioms failed_pair
#print axioms seed_partition
#print axioms seed_disjoint
#print axioms singleton_share
#print axioms seed_comparison
#print axioms initial_invariant
#print axioms rotated_invariant
#print axioms appended_invariant
#print axioms share_mono
#print axioms share_map
#print axioms revalue_pair
#print axioms bundle_disjoint
#print axioms padded_nonneg
#print axioms padded_antitone
#print axioms ordered_antitone
#print axioms top_remaining
#print axioms mem_bundle
#print axioms renamed_bundle
#print axioms recover_certified
#print axioms algorithm_certified
#print axioms end_to_end
#print axioms general_additive_goods
#print axioms complete_allocation
#print axioms Thirteen.strict_common_order
#print axioms Thirteen.real_total
#print axioms Thirteen.real_share
#print axioms Thirteen.winning_table
#print axioms Thirteen.winning_score
#print axioms Thirteen.goods_or
#print axioms Thirteen.goods_and
#print axioms Thirteen.goods_flip
#print axioms Thirteen.remaining_mem
#print axioms Thirteen.maskValue_eq
#print axioms Thirteen.improve_pair
#print axioms Thirteen.Masks.add_get
#print axioms Thirteen.agrees_next
#print axioms Thirteen.rejection_sound
#print axioms Thirteen.winner_masks
#print axioms Thirteen.checked_tree_sound
#print axioms Thirteen.branch_checked
#print axioms Thirteen.certificate_valid
#print axioms Thirteen.unique_optimum
#print axioms Thirteen.optimal_pmms_factor
#print axioms Thirteen.no_exact_pmms
#print axioms initialBundles
#print axioms clearCycles
#print axioms runInsertions
#print axioms orderedResult
#print axioms pickPrefix
#print axioms matchPrefix
#print axioms sortOutside
#print axioms replacement
#print axioms commonRanking
#print axioms algorithm

end EndToEnd
