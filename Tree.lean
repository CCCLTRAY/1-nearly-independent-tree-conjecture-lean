import Init
set_option autoImplicit false

-- A forest is also the list of children of an implicit root.
inductive F where
  | nil
  | cons (children siblings : F)
open F

def size : F → Nat
  | nil => 0
  | cons t u => size t + size u + 1

-- Count and sum of 2|S| - |V|. Products combine independent choices.
structure W where
  n : Int
  d : Int
deriving DecidableEq, Repr
instance : Add W := ⟨fun x y => ⟨x.n+y.n,x.d+y.d⟩⟩
instance : Mul W := ⟨fun x y => ⟨x.n*y.n,x.d*y.n+x.n*y.d⟩⟩
def no : W := ⟨1,-1⟩
def yes : W := ⟨1,1⟩

-- a,b: zero induced edges; c,d: one. Parent absent/present respectively.
-- Include edges to the parent, but charge its vertex only when closing.
structure M where
  a : W
  b : W
  c : W
  d : W

def unitM : M := ⟨⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩
def branch (x : M) : M :=
  ⟨no*x.a + yes*x.b, no*x.a, no*x.c + yes*x.d, no*x.c + yes*x.b⟩
def mix (x y : M) : M :=
  ⟨x.a*y.a, x.b*y.b, x.c*y.a + x.a*y.c, x.d*y.b + x.b*y.d⟩
def dp : F → M
  | nil => unitM
  | cons t u => mix (branch (dp t)) (dp u)
def part (x z : M) : W := no*x.c*z.a + yes*x.d*z.b
def total (x : M) : W := no*x.c + yes*x.d
def score (t : F) := total (dp t)


@[simp] theorem np (x y : W) : (x+y).n = x.n+y.n := rfl
@[simp] theorem dp' (x y : W) : (x+y).d = x.d+y.d := rfl
@[simp] theorem nm (x y : W) : (x*y).n = x.n*y.n := rfl
@[simp] theorem dm (x y : W) : (x*y).d = x.d*y.n+x.n*y.d := rfl
theorem extW {x y : W} (h : x.n=y.n) (k : x.d=y.d) : x=y := by cases x; cases y; simp_all
macro "calcW" : tactic => `(tactic|
  (apply extW <;> simp [part,total,mix,branch,no,yes,unitM] <;> grind))

theorem base (x : M) : part x unitM = total x := by calcW
theorem swap (x y z : M) :
    total (mix (mix (branch x) y) z) = total (mix x (branch (mix y z))) := by calcW
theorem splitW (x y z : M) :
    part (mix (branch x) y) z =
    part y (mix (branch x) z) + part x (branch (mix y z)) +
    yes*x.b*(yes*(mix y z).b) := by calcW

def leaves : Nat → F
  | 0 => nil
  | k+1 => cons nil (leaves k)
def R (k : Nat) := cons (cons (leaves k) nil) nil

abbrev B (w : W) (r : Int) := 0 ≤ w.n ∧ 3*w.d ≤ r*w.n
theorem B.prod {x y : W} {r s : Int} (h : B x r) (k : B y s) : B (x*y) (r+s) := by
  simp only [B, nm, dm] at *
  have := Int.mul_le_mul_of_nonneg_right h.2 k.1
  have := Int.mul_le_mul_of_nonneg_left k.2 h.1
  exact ⟨Int.mul_nonneg h.1 k.1, by grind⟩

theorem B.add {x y : W} {r : Int} (h : B x r) (k : B y r) : B (x+y) r := by
  simp only [B, np, dp'] at *
  grind

theorem B.relax {x : W} {r s : Int} (h : B x r) (le : r ≤ s) : B x s :=
  ⟨h.1, Int.le_trans h.2 (Int.mul_le_mul_of_nonneg_right le h.1)⟩

theorem basics (t : F) : B (dp t).a 0 ∧ B (dp t).b 0 ∧ (dp t).b.n ≤ (dp t).a.n := by
  induction t with
  | nil => decide
  | cons t u h k =>
    obtain ⟨ha,hb,hab⟩ := h
    obtain ⟨ka,kb,kab⟩ := k
    have j : B (branch (dp t)).a 0 := by
      simp [branch,B,no,yes] at *
      omega
    have l : B (branch (dp t)).b 0 := (B.prod (x:=no) (r:=-3) (by decide) ha).relax (by decide)
    refine ⟨j.prod ka, l.prod kb, ?_⟩
    simp [dp,mix,branch,no,yes]
    exact Int.mul_le_mul (Int.le_add_of_nonneg_right hb.1) kab kb.1 (Int.add_nonneg ha.1 hb.1)

theorem b₁ (t u : F) : B (dp (cons t u)).b (-3) := by
  change B (no * (dp t).a * (dp u).b) (-3)
  simpa using (B.prod (x:=no) (r:=-3) (by decide) (basics t).1).prod (basics u).2.1

theorem flat (t : F) : t = leaves (size t) ∨ B (dp t).a (-2) := by
  induction t with
  | nil => exact .inl rfl
  | cons t u ht hu =>
    cases t with
    | nil =>
      rcases hu with h | h
      · left
        simp [size, leaves]
        exact h
      · exact .inr ((show B (branch (dp nil)).a 0 by decide).prod h)
    | cons v w =>
      right
      suffices j : B (branch (dp (cons v w))).a (-2) from j.prod (basics u).1
      have a := (basics (cons v w)).1
      have k := b₁ v w
      have l := (basics (cons v w)).2.2
      have alt : 2*(dp (cons v w)).b.n ≤ (dp (cons v w)).a.n ∨ B (dp (cons v w)).a (-2) := by
        rcases ht with e | e
        · simp [size, leaves] at e
          rw [e.1]
          left
          have := (basics w).2.2
          simp [dp,mix,branch,no,yes,unitM]
          omega
        · exact .inr e
      simp only [branch,no,yes,B,np,dp',nm,dm] at a k alt ⊢
      omega

theorem sharp (t u : F) :
    cons t u = cons (leaves (size t)) nil ∨ B (dp (cons t u)).b (-5) := by
  cases u with
  | cons x y =>
    exact .inr (((B.prod (x:=no) (r:=-3) (by decide) (basics t).1).prod (b₁ x y)).relax (by decide))
  | nil =>
    rcases flat t with h | h
    · exact .inl (congrArg (fun x => cons x nil) h)
    · right
      change B (no * (dp t).a * (dp nil).b) (-5)
      simpa using ((B.prod (x:=no) (r:=-3) (by decide) h).prod (basics nil).2.1)

def join : F → F → F
  | nil, z => z
  | cons t u, z => cons t (join u z)
@[simp] theorem sizeJ (y z : F) : size (join y z) = size y + size z := by
  induction y <;> simp_all [join,size] <;> omega

theorem dpJ (y z : F) : dp (join y z) = mix (dp y) (dp z) := by
  induction y with
  | nil =>
    simp [join,dp,mix,unitM]
    cases dp z
    congr 1 <;> calcW
  | cons t u _ h =>
    simp only [join,dp,h]
    unfold mix
    congr 1 <;> calcW

theorem perm (x y z : M) :
    total (mix (mix (branch x) y) z) = total (mix y (mix (branch x) z)) := by calcW
theorem rightId (x : M) : mix x unitM = x := by
  cases x
  unfold mix
  congr 1 <;> calcW
theorem leftId (x : M) : mix unitM x = x := by
  cases x
  unfold mix
  congr 1 <;> calcW

-- If the edge has a leaf endpoint and only one neighbour off the edge,
-- its residual forest must contain an edge unless we have the extremizer.
theorem edge (x y : F)
    (hn : 1 ≤ size x + size y)
    (h : total (mix (dp x) (branch (dp y))) ≠ score (R (size x + size y - 1))) :
    B (yes*(dp x).b*(yes*(dp y).b)) 1 := by
  have e : B yes 3 := by decide
  cases x <;> cases y
  · simp [size] at hn
  · rename_i t u
    rcases sharp t u with eq | k
    · exfalso
      apply h
      have a := (F.cons.inj eq).2
      simp only [size,a,Nat.zero_add,Nat.add_zero,Nat.add_sub_cancel]
      rw [a] at eq
      rw [eq]
      simp [score,R,dp,leftId,rightId]
    · exact (e.prod (basics nil).2.1).prod (e.prod k)
  · rename_i t u
    rcases sharp t u with eq | k
    · exfalso
      apply h
      have a : u = nil := (F.cons.inj eq).2
      simp only [size, a, Nat.add_zero,Nat.add_sub_cancel]
      rw [a] at eq
      rw [eq]
      have v := swap (dp (cons (leaves (size t)) nil)) unitM unitM
      simp only [rightId] at v
      simpa only [score,R,dp,rightId] using v.symm
    · exact (e.prod k).prod (e.prod (basics nil).2.1)
  · rename_i v w t u
    exact ((e.prod (b₁ v w)).prod (e.prod (b₁ t u))).relax (by decide)

-- z is the rest of the tree at the same root. Partition by the unique edge.
theorem bound (t z : F) (hn : 2 ≤ size t + size z)
    (h : total (mix (dp t) (dp z)) ≠ score (R (size t + size z - 2))) :
    B (part (dp t) (dp z)) 1 := by
  induction t generalizing z with
  | nil => simp [part,dp,unitM,no,yes,B]
  | cons x y hx hy =>
    simp only [size,dp] at h hn ⊢
    rw [splitW]
    have e := h
    rw [swap] at e
    rw [perm] at h
    refine B.add (B.add ?_ ?_) ?_
    · apply hy (cons x z)
      · simp only [size]; omega
      · simp only [dp,size]
        grind
    · have q := hx (cons (join y z) nil)
      simp only [size,sizeJ,dp, rightId,Nat.add_zero,dpJ] at q
      apply q (by omega)
      grind
    · have q := edge x (join y z)
      rw [sizeJ,dpJ] at q
      apply q (by omega)
      grind

theorem star (k : Nat) : dp (leaves k) =
    ⟨⟨2^k,0⟩,⟨1,-k⟩,⟨0,0⟩,⟨k,k*(2-(k:Int))⟩⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [leaves,dp,ih,mix]
    congr 1 <;> apply extW <;> simp [branch,unitM,no,yes,Int.pow_succ] <;> grind

theorem formula (k : Nat) : score (R k) =
    ⟨2^k + 2*k + 1, 2^k - 2*(k:Int)^2 + 3*k + 1⟩ := by
  simp only [R,score,dp,rightId,star]
  calcW

theorem big (k : Nat) (h : 7 ≤ k) :
    6*(k:Int)^2 < 2*2^k + 7*k + 2 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction m with
  | zero => decide
  | succ m ih =>
    rw [← Nat.add_assoc]
    generalize hk : 7 + m = k at *
    change 6*((↑(k+1 : Nat)):Int)^2 < 2*2^(k+1) + 7*↑(k+1 : Nat) + 2
    have a := Int.mul_nonneg (show 0 ≤ (k:Int)-7 by omega) (show 0 ≤ (k:Int)-7 by omega)
    rw [Int.pow_succ]
    grind

-- All ordered forests of n vertices, via the first-child/next-sibling split.
def enum : Nat → Nat → List F
  | _, 0 => [nil]
  | 0, _+1 => []
  | f+1, n+1 => (List.range (n+1)).flatMap fun i =>
    (enum f i).flatMap fun t => (enum f (n-i)).map (cons t)

theorem complete (t : F) (f : Nat) (h : size t ≤ f) : t ∈ enum f (size t) := by
  induction t generalizing f with
  | nil => cases f <;> simp [size,enum]
  | cons x y hx hy =>
    simp only [size] at *
    cases f with
    | zero => omega
    | succ f =>
      rw [enum]
      apply List.mem_flatMap.mpr
      refine ⟨size x,List.mem_range.mpr (by omega),?_⟩
      rw [Nat.add_sub_cancel_left]
      exact List.mem_flatMap.mpr ⟨x,hx f (by omega),List.mem_map.mpr ⟨y,hy f (by omega),rfl⟩⟩

def wins (x y : W) : Bool := decide (x.d*y.n ≤ y.d*x.n)

set_option maxHeartbeats 8000000 in
theorem small : (List.range 6).all (fun i =>
    (enum 8 (i+3)).all fun t => wins (score t) (score (R (i+1)))) = true := by
  decide +kernel

theorem order_R (k : Nat) : size (R k) = k + 2 := by
  have h : size (leaves k) = k := by
    induction k <;> simp_all [leaves,size]
  simp [R,size,h]

-- The implicit root gives n = size t + 1. For equal orders, comparing
-- averages is equivalent to comparing the centered sums divided by counts.
theorem extremal (t : F) (h : 3 ≤ size t) :
    let y := score (R (size t - 2))
    (score t).d * y.n ≤ y.d * (score t).n := by
  dsimp only
  by_cases ht : size t ≤ 8
  · have m := List.all_eq_true.mp small (size t - 3) (List.mem_range.mpr (by omega))
    rw [show size t - 3 + 3 = size t by omega, show size t - 3 + 1 = size t - 2 by omega] at m
    exact of_decide_eq_true (List.all_eq_true.mp m t (complete t 8 ht))
  by_cases eq : score t = score (R (size t - 2))
  · simp [eq]
  have q := bound t nil (by simp [size]; omega)
  simp only [dp,rightId,base,size,Nat.add_zero] at q
  obtain ⟨hn,hd⟩ : B (score t) 1 := q eq
  rw [formula]
  have b := big (size t - 2) (by omega)
  generalize size t - 2 = k at *
  dsimp
  have p : 0 ≤ (2:Int)^k + 2*k + 1 := by
    have : 0 ≤ (2:Int)^k := Int.pow_nonneg (by decide)
    omega
  have := Int.mul_le_mul_of_nonneg_right hd p
  have := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt b) hn
  grind

theorem positive (t : F) (h : 0 < size t) : 0 < (score t).n := by
  have aux (u : F) : 0 < (dp u).a.n ∧ 0 < (dp u).b.n ∧
      0 ≤ (dp u).c.n ∧ 0 ≤ (dp u).d.n ∧ (0 < size u → 0 < (dp u).d.n) := by
    induction u with
    | nil => decide
    | cons x y hx hy =>
      simp [dp,mix,branch,no,yes,size]
      have j := Int.mul_pos (show 0 < (dp x).c.n + (dp x).b.n by omega) hy.2.1
      have k := Int.mul_nonneg (Int.le_of_lt hx.1) hy.2.2.2.1
      refine ⟨Int.mul_pos (by omega) hy.1, Int.mul_pos hx.1 hy.2.1,
        Int.add_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg (by omega) (by omega)),
        by omega, by omega⟩
  have := aux t
  simp [score,total,no,yes]
  omega

#print axioms positive
#print axioms extremal
