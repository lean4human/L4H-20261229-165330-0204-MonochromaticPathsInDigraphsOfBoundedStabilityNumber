import Target
import Mathlib.Topology.Sion
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.EquivFin

open Finset

def bltProb (V : Type) [Fintype V] : Set (V → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

theorem blt_single {V : Type} [Fintype V] [DecidableEq V] (i : V) :
    Pi.single i 1 ∈ bltProb V := by
  constructor
  · intro j
    simp only [Pi.single_apply]
    split <;> simp
  · simp [Pi.single_apply]

theorem blt_convex (V : Type) [Fintype V] : Convex ℝ (bltProb V) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro i
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib,
      ← mul_sum, hx.2, hy.2, mul_one, hab]

theorem blt_compact (V : Type) [Fintype V] : IsCompact (bltProb V) := by
  have cl : IsClosed (bltProb V) := by
    change IsClosed ({x : V → ℝ | ∀ i, 0 ≤ x i} ∩ {x | ∑ i, x i = 1})
    refine IsClosed.inter ?_ (isClosed_eq (by fun_prop) continuous_const)
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : V → ℝ)) (b := 1)) cl
  intro x hx
  refine ⟨hx.1, fun i => ?_⟩
  exact (single_le_sum (fun j _ => hx.1 j) (mem_univ i)).trans hx.2.le

theorem blt_game {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] (R : V → Finset V)
    (c : ℝ) (h : ∀ x ∈ bltProb V, ∃ j : V, c ≤ ∑ i ∈ univ.filter (fun i => j ∈ R i), x i) :
    ∃ y ∈ bltProb V, ∀ i, c ≤ ∑ j ∈ R i, y j := by
  classical
  let f (x y : V → ℝ) := ∑ i, x i * ∑ j ∈ R i, y j
  have ne : (bltProb V).Nonempty := ⟨_,blt_single (Classical.arbitrary V)⟩
  have cv := blt_convex V
  have cp := blt_compact V
  have cx (y : V → ℝ) : ConvexOn ℝ (bltProb V) (fun x => f x y) := by
    refine ⟨cv, fun x _ z _ a b _ _ _ => le_of_eq ?_⟩
    simp only [f,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
      sum_add_distrib,mul_sum]
  have cy (x : V → ℝ) : ConcaveOn ℝ (bltProb V) (fun y => f x y) := by
    refine ⟨cv, fun y _ z _ a b _ _ _ => le_of_eq ?_⟩
    simp only [f,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,mul_add,mul_sum]
    congr 1 <;> apply sum_congr rfl <;> intro i _ <;> apply sum_congr rfl <;> intro j _ <;> ring
  obtain ⟨x,hx,y,hy,s⟩ := Sion.exists_isSaddlePointOn (f := f) ne cv cp
    (fun y _ => ContinuousOn.lowerSemicontinuousOn (by unfold f; fun_prop))
    (fun y _ => (cx y).quasiconvexOn) cv ne cp
    (fun x _ => ContinuousOn.upperSemicontinuousOn (by unfold f; fun_prop))
    (fun x _ => (cy x).quasiconcaveOn)
  obtain ⟨j,hj⟩ := h x hx
  refine ⟨y,hy,fun i => ?_⟩
  have hi := s _ (blt_single i) _ (blt_single j)
  have hl : f x (Pi.single j 1) = ∑ t ∈ univ.filter (fun t => j ∈ R t), x t := by
    simp only [f,sum_filter]
    apply sum_congr rfl
    intro t _
    simp [Pi.single_apply, mul_ite]
  rw [hl] at hi
  apply (hj.trans hi).trans
  simp [f, Pi.single_apply, ite_mul]

theorem blt_pos {V : Type} {s : Finset V} {f : V → ℝ} (h : 0 < ∑ i ∈ s, f i) :
    ∃ i ∈ s, 0 < f i := by
  by_contra! bad
  exact h.not_ge (sum_nonpos bad)

theorem blt_union {V : Type} [DecidableEq V] {L : Type} (s : Finset L)
    (f : L → Finset V) (y : V → ℝ) (hy : ∀ i, 0 ≤ y i) :
    (∑ j ∈ s.biUnion f, y j) ≤ ∑ i ∈ s, ∑ j ∈ f i, y j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    apply le_trans _ (add_le_add_right ih _)
    exact le_trans (le_add_of_nonneg_right (sum_nonneg (s := f i ∩ s.biUnion f)
      (f := y) (fun j _ => hy j))) sum_union_inter.le

theorem blt_double {V : Type} [DecidableEq V] (A B : Finset V) (x y : V → ℝ)
    (R : V → Finset V) :
    ∑ i ∈ A, x i * (∑ j ∈ B.filter (fun j => j ∈ R i), y j) =
    ∑ j ∈ B, y j * (∑ i ∈ A.filter (fun i => j ∈ R i), x i) := by
  simp only [sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [mul_comm]

theorem blt_small {V : Type} [DecidableEq V] (S : Finset V) (x : V → ℝ)
    (R : V → Finset V) (hx : ∀ i, 0 ≤ x i) (c : ℝ) (pos : 0 < ∑ i ∈ S, x i)
    (bound : ∀ j ∈ S, (∑ i ∈ S.filter (fun i => j ∈ R i), x i) < c) :
    ∃ i ∈ S, (∑ j ∈ S.filter (fun j => j ∈ R i), x j) ≤ c := by
  by_contra! bad
  have he := blt_double S S x x R
  obtain ⟨t,ht,pt⟩ := blt_pos pos
  have hl : (∑ i ∈ S, x i * c) < ∑ i ∈ S, x i * (∑ j ∈ S.filter (fun j => j ∈ R i), x j) :=
    sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (bad i hi).le (hx i))
      ⟨t,ht,mul_lt_mul_of_pos_left (bad t ht) pt⟩
  rw [he] at hl
  exact hl.not_ge (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (bound i hi).le (hx i))

theorem blt_pack {V : Type} [DecidableEq V] (R : V → Finset V) (ref : ∀ i, i ∈ R i)
    (x : V → ℝ) (hx : ∀ i, 0 ≤ x i) (c : ℝ) (hc : 0 < c)
    (a : ℕ) (S : Finset V) (mass : 2 * a * c < ∑ i ∈ S, x i)
    (bound : ∀ j ∈ S, (∑ i ∈ S.filter (fun i => j ∈ R i), x i) < c) :
    ∃ U : Finset V, U ⊆ S ∧ a < U.card ∧ ∀ i ∈ U, ∀ j ∈ U, i ≠ j → j ∉ R i := by
  induction a generalizing S with
  | zero =>
    obtain ⟨i,hi,_⟩ := blt_pos (f := x) (s := S) (by simpa using mass)
    exact ⟨{i},singleton_subset_iff.mpr hi,by simp,by simp⟩
  | succ a ih =>
    obtain ⟨t,ht,low⟩ := blt_small S x R hx c (lt_of_le_of_lt (by positivity) mass) bound
    let A := S.filter (fun i => i ∈ R t)
    let B := S.filter (fun i => t ∈ R i)
    let T := S \ (A ∪ B)
    have small : (∑ i ∈ A ∪ B, x i) ≤ c+c := by
      have hu : (∑ i ∈ A ∪ B, x i) + (∑ i ∈ A ∩ B, x i) = (∑ i ∈ A, x i) + ∑ i ∈ B, x i := sum_union_inter
      have hi : 0 ≤ ∑ i ∈ A ∩ B, x i := sum_nonneg fun i _ => hx i
      have hb : (∑ i ∈ B, x i) < c := bound t ht
      change (∑ i ∈ A, x i) ≤ c at low
      linarith
    have sub : A ∪ B ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
    have large : 2 * a * c < ∑ i ∈ T, x i := by
      have he : (∑ i ∈ T, x i) + (∑ i ∈ A ∪ B, x i) = ∑ i ∈ S, x i := sum_sdiff sub
      rw [Nat.cast_succ] at mass
      linarith
    have ts : T ⊆ S := sdiff_subset
    obtain ⟨U,us,sz,free⟩ := ih T large (fun j hj =>
      lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ ts)
        (fun i _ _ => hx i)) (bound j (ts hj)))
    have miss (i : V) (hi : i ∈ U) : i ∉ R t ∧ t ∉ R i := by
      have h := (mem_sdiff.mp (us hi)).2
      simpa [A,B,ts (us hi)] using h
    have nt : t ∉ U := fun h => (miss t h).1 (ref t)
    refine ⟨insert t U,insert_subset ht (Subset.trans us ts),?_,?_⟩
    · rw [card_insert_of_notMem nt]; omega
    intro i hi j hj ne
    rcases mem_insert.mp hi with ei|hiU <;> rcases mem_insert.mp hj with ej|hjU
    · exact (ne (ei.trans ej.symm)).elim
    · rw [ei]; exact (miss _ hjU).1
    · rw [ej]; exact (miss _ hiU).2
    · exact free i hiU j hjU ne

theorem blt_hit {V : Type} [Fintype V] [DecidableEq V] (R : V → Finset V)
    (y z : V → ℝ) (hy : y ∈ bltProb V) (hz : z ∈ bltProb V)
    (c : ℝ) (hc : 0 < c) (B : Finset V) (dense : ∀ i ∈ B, c ≤ ∑ j ∈ R i, y j)
    (n : ℕ) (hn : 1 < n * (c*c)) :
    ∃ T : Finset V, T.card ≤ n ∧ (∑ i ∈ B.filter (fun i => Disjoint (R i) T), z i) < c := by
  classical
  by_contra! bad
  have step (m : ℕ) (hm : m ≤ n) : ∃ T : Finset V, T.card ≤ m ∧
      (∑ i ∈ B.filter (fun i => Disjoint (R i) T), z i) + m * (c*c) ≤ 1 := by
    induction m with
    | zero =>
      refine ⟨∅, by simp, ?_⟩
      simp only [Nat.cast_zero,zero_mul,add_zero]
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hz.1 i)).trans hz.2.le
    | succ m ih =>
      obtain ⟨T,ht,small⟩ := ih (by omega)
      let U := B.filter (fun i => Disjoint (R i) T)
      have big : c ≤ ∑ i ∈ U, z i := bad T (by omega)
      have h : ∃ j : V, c*c ≤ ∑ i ∈ U.filter (fun i => j ∈ R i), z i := by
        by_contra! miss
        have he := blt_double U univ z y R
        have lower : c*c ≤ ∑ i ∈ U, z i * (∑ j ∈ univ.filter (fun j => j ∈ R i), y j) := by
          apply (mul_le_mul_of_nonneg_right big hc.le).trans
          rw [sum_mul]
          apply sum_le_sum
          intro i hi
          apply mul_le_mul_of_nonneg_left _ (hz.1 i)
          simpa using dense i (mem_filter.mp hi).1
        rw [he] at lower
        obtain ⟨t,tv,pt⟩ := blt_pos (show 0 < ∑ i, y i by rw [hy.2]; exact zero_lt_one)
        have upper : (∑ j, y j * (∑ i ∈ U.filter (fun i => j ∈ R i), z i)) < ∑ j, y j * (c*c) :=
          sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (miss j).le (hy.1 j))
            ⟨t,tv,mul_lt_mul_of_pos_left (miss t) pt⟩
        rw [← sum_mul,hy.2,one_mul] at upper
        exact upper.not_ge lower
      obtain ⟨j,hj⟩ := h
      refine ⟨insert j T, (card_insert_le _ _).trans (by omega), ?_⟩
      have e : B.filter (fun i => Disjoint (R i) (insert j T)) = U.filter (fun i => j ∉ R i) := by
        ext i
        simp [U,Finset.disjoint_insert_right,and_assoc,and_left_comm,and_comm]
      rw [e,Nat.cast_succ]
      have split := sum_filter_add_sum_filter_not U (fun i => j ∈ R i) z
      change (∑ i ∈ U, z i) + m * (c*c) ≤ 1 at small
      linarith
  obtain ⟨T,_,ht⟩ := step n le_rfl
  have hpos : 0 ≤ ∑ i ∈ B.filter (fun i => Disjoint (R i) T), z i :=
    sum_nonneg fun i _ => hz.1 i
  linarith

theorem blt_density {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (k a : ℕ) (R : Fin k → V → Finset V) (ref : ∀ l i, i ∈ R l i)
    (hk : 0 < k)
    (stab : ∀ U : Finset V, (∀ i ∈ U, ∀ j ∈ U, i ≠ j → ∀ l, j ∉ R l i) → U.card ≤ a)
    (c : ℝ) (hc : 0 < c) (hsmall : 2 * a * (k*c) + k*c < 1)
    (S : Finset V) :
    ∃ y ∈ bltProb V, ∀ i ∈ S, ∃ l, c ≤ ∑ j ∈ S ∩ R l i, y j := by
  classical
  let U (i : V) := univ.biUnion (fun l => R l i)
  let A (i : V) := if i ∈ S then S ∩ U i else univ
  have hu (i : V) : i ∈ U i := mem_biUnion.mpr ⟨⟨0,hk⟩,mem_univ _,ref _ i⟩
  have hgame : ∀ x ∈ bltProb V, ∃ j : V, (k:ℝ)*c ≤ ∑ i ∈ univ.filter (fun i => j ∈ A i), x i := by
    intro x hx
    by_contra! misses
    have out : (∑ i ∈ univ \ S, x i) < k*c := by
      let v : V := Classical.arbitrary V
      refine lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hx.1 i)) (misses v)
      intro i hi
      simp [A,(mem_sdiff.mp hi).2]
    have total : (∑ i ∈ univ \ S, x i) + ∑ i ∈ S, x i = 1 :=
      (sum_sdiff (subset_univ S)).trans hx.2
    have inner : ∀ j ∈ S, (∑ i ∈ S.filter (fun i => j ∈ U i), x i) < k*c := by
      intro j hj
      refine lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hx.1 i)) (misses j)
      intro i hi
      obtain ⟨his,hji⟩ := mem_filter.mp hi
      simp [A,his,hj,hji]
    obtain ⟨T,_,big,ind⟩ := blt_pack U hu x hx.1 (k*c) (by positivity) a S (by linarith) inner
    exact big.not_ge (stab T fun i hi j hj ne l h =>
      ind i hi j hj ne (mem_biUnion.mpr ⟨l,mem_univ _,h⟩))
  obtain ⟨y,hy,h⟩ := blt_game A _ hgame
  refine ⟨y,hy,?_⟩
  intro i hi
  by_contra! low
  have hs := h i
  have eq : A i = univ.biUnion (fun l => S ∩ R l i) := by
    ext j
    simp [A,hi,U]
  rw [eq] at hs
  have up : ∑ j ∈ univ.biUnion (fun l => S ∩ R l i), y j ≤
      ∑ l, ∑ j ∈ S ∩ R l i, y j := by
    exact blt_union _ _ _ hy.1
  have lt : (∑ l, ∑ j ∈ S ∩ R l i, y j) < ∑ _l : Fin k, c :=
    sum_lt_sum (fun l _ => (low l).le) ⟨⟨0,hk⟩,mem_univ _,low _⟩
  simpa using (hs.trans up).trans_lt lt

theorem blt_tree {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (k a : ℕ) (R : Fin k → V → Finset V) (ref : ∀ l i, i ∈ R l i)
    (tr : ∀ l i j, j ∈ R l i → ∀ t ∈ R l j, t ∈ R l i)
    (hk : 0 < k)
    (stab : ∀ U : Finset V, (∀ i ∈ U, ∀ j ∈ U, i ≠ j → ∀ l, j ∉ R l i) → U.card ≤ a)
    (c : ℝ) (hc : 0 < c) (hsmall : 2 * a * (k*c) + k*c < 1)
    (n : ℕ) (hn : 1 < n * (c*c))
    (m : ℕ) (S : Finset V) (F : Finset (Fin k)) (size : F.card < m)
    (past : ∀ l ∉ F, ∃ z ∈ bltProb V, ∀ i ∈ S, c ≤ ∑ j ∈ R l i, z j) :
    ∃ T : Finset V, T.card ≤ k^m * n ∧ ∀ i ∈ S, ∃ l, ∃ j ∈ T, j ∈ R l i := by
  classical
  induction m generalizing S F with
  | zero => omega
  | succ m ih =>
    obtain ⟨y,hy,d⟩ := blt_density k a R ref hk stab c hc hsmall S
    let B (l : Fin k) := S.filter (fun i => c ≤ ∑ j ∈ S ∩ R l i, y j)
    have branch (l : Fin k) :
        ∃ T : Finset V, T.card ≤ k^m * n ∧ ∀ i ∈ B l, ∃ r, ∃ j ∈ T, j ∈ R r i := by
      by_cases hl : l ∈ F
      · apply ih (B l) (F.erase l)
        · rw [card_erase_of_mem hl]
          have := card_pos.mpr (show F.Nonempty from ⟨l,hl⟩)
          omega
        intro r hr
        by_cases e : r = l
        · subst r
          refine ⟨y,hy,fun i hi => ?_⟩
          exact (mem_filter.mp hi).2.trans (sum_le_sum_of_subset_of_nonneg
            inter_subset_right (fun j _ _ => hy.1 j))
        obtain ⟨z,hz,old⟩ := past r (fun h => hr (mem_erase.mpr ⟨e,h⟩))
        exact ⟨z,hz,fun i hi => old i (mem_filter.mp hi).1⟩
      obtain ⟨z,hz,old⟩ := past l hl
      obtain ⟨T,ht,hit⟩ := blt_hit (R l) z y hz hy c hc S old n hn
      refine ⟨T,ht.trans (Nat.le_mul_of_pos_left _ (pow_pos hk _)),?_⟩
      intro i hi
      refine ⟨l,?_⟩
      by_contra! miss
      have sub : S ∩ R l i ⊆ S.filter (fun q => Disjoint (R l q) T) := by
        intro q hq
        obtain ⟨qs,qr⟩ := mem_inter.mp hq
        exact mem_filter.mpr ⟨qs,disjoint_left.mpr fun t h1 h2 =>
          miss t h2 (tr l i q qr t h1)⟩
      exact hit.not_ge ((mem_filter.mp hi).2.trans
        (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => hy.1 j)))
    choose T ht cover using branch
    refine ⟨univ.biUnion T,?_,?_⟩
    · apply card_biUnion_le.trans
      apply (sum_le_sum (fun l _ => ht l)).trans
      simp [pow_succ]
      exact le_of_eq (by ring)
    · intro i hi
      obtain ⟨l,hl⟩ := d i hi
      obtain ⟨r,j,hj,e⟩ := cover l i (mem_filter.mpr ⟨hi,hl⟩)
      exact ⟨r,j,mem_biUnion.mpr ⟨l,mem_univ _,hj⟩,e⟩

theorem blt_finish {V : Type} [Fintype V] {k n : ℕ}
    (D : Digraph V) (color : V → V → Fin k)
    (T : Finset V) (bound : T.card ≤ n)
    (cover : ∀ x : V, ∃ l, ∃ j ∈ T, x = j ∨
      Relation.TransGen (fun u v => D.Adj u v ∧ color u v = l) x j) :
    ReachesUnion D color n := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card T ≤ Fintype.card (Fin n) by simpa using bound)
  refine ⟨fun i => {x | ∃ h : x ∈ T, e ⟨x,h⟩ = i},?_,?_⟩
  · rintro i x ⟨hx,ex⟩ y ⟨hy,ey⟩ ne
    exact (ne (congrArg Subtype.val (e.injective (ex.trans ey.symm)))).elim
  · intro x
    obtain ⟨l,j,hj,rfl|path⟩ := cover x
    · exact Or.inl ⟨_,hj,rfl⟩
    · exact Or.inr ⟨_,j,⟨hj,rfl⟩,l,path⟩

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro k hk a
  let c : ℝ := 1 / (2 * a * k + k + 1 : ℝ)
  have hc : 0 < c := by unfold c; positivity
  have small : 2 * a * (k*c) + k*c < 1 := by
    have e : (2 * a * k + k + 1 : ℝ) * c = 1 := by
      unfold c
      exact mul_one_div_cancel (by positivity)
    linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / (c*c))
  have hn' : 1 < n * (c*c) := (div_lt_iff₀ (by positivity)).mp hn
  refine ⟨k^(k+1)*n, ?_⟩
  intro V inst D color hs
  cases isEmpty_or_nonempty V with
  | inl h =>
    exact ⟨fun _ => ∅,fun _ x => by simp,fun x => isEmptyElim x⟩
  | inr h =>
    let R (l : Fin k) (i : V) := univ.filter fun j => i = j ∨
      Relation.TransGen (fun u v => D.Adj u v ∧ color u v = l) i j
    have ref : ∀ l i, i ∈ R l i := fun l i => mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩
    have tr : ∀ l i j, j ∈ R l i → ∀ t ∈ R l j, t ∈ R l i := by
      intro l i j hj t ht
      rcases (mem_filter.mp hj).2 with rfl|p
      · exact ht
      rcases (mem_filter.mp ht).2 with rfl|q
      · exact hj
      exact mem_filter.mpr ⟨mem_univ _,Or.inr (p.trans q)⟩
    have stab : ∀ U : Finset V, (∀ i ∈ U, ∀ j ∈ U, i ≠ j → ∀ l, j ∉ R l i) → U.card ≤ a := by
      intro U free
      have hu : StableVertices D (U : Set V) := by
        intro i hi j hj ne adj
        exact free i hi j hj ne (color i j) (mem_filter.mpr
          ⟨mem_univ _,Or.inr (.single ⟨adj,rfl⟩)⟩)
      simpa [Nat.card_eq_fintype_card] using hs _ hu
    obtain ⟨T,ht,cover⟩ := blt_tree k a R ref tr hk stab c hc small n hn'
      (k+1) univ univ (by simp) (by simp)
    apply blt_finish D color T ht
    intro x
    obtain ⟨l,j,hj,hR⟩ := cover x (mem_univ _)
    exact ⟨l,j,hj,(mem_filter.mp hR).2⟩
