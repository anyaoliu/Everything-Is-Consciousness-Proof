/-
Original theory and core argument: Anyao Liu (刘安尧)
-/

import Lean

/-!
# Lean 完整证明与审计

《一场从未发生又不断燃烧的梦》中已按作用域形式化的论证。本文件使用 Lean 4.19.0，合并原审计、完整性证明及附录 C17A 关于意识与真正虚无的证明。

运行 `lean Dream_Complete_Audit_ZH.lean` 核验整份源码。

## “一切都是意识”这一构成归属命题的无条件证明

本证明以“至少一次体验确实发生”为唯一经验起点。“无条件”指无需第二项经验事实，
也无需预设任何实际根已经归属于意识。本体归属在本书采用的构成意义下不能任意赋值，
这一点已经由 `ExperienceCriteria.Direct.fromExperienceDirect` 证明。

取任一现实 `v`。对它的完整说明必须保留每次实际体验
如何被感受到，收录所有实际根，并收录已纳入项的每一项构成根据。比如，疼痛确实发生时，
把这次感受记作瘙痒，即使记对了“有体验发生”，也会漏掉这个现实的一项事实。

本书以构成归属表述“一切都是意识”。对上述现实的每一份完整说明，
`ExperienceCriteria.sameWitnessPaysThree` 证明同一次体验就能见证三项判据。它实际发生了，
说明保留了它的发生，也保留了它具体如何被感受到。`ExperienceCriteria.Direct.fromExperienceDirect`
进一步证明，对每个实际根，沿其构成关系逐步追溯，每一项根据都在这份满足体验判据的说明中。
这些性质给出此处所说的内在归属。若把同一个实际根判为严格异本体，就必须指出
其构成链上有一项根据落在这份完整说明之外。`ExperienceCriteria.Direct.directC2` 排除了
这种见证。因此，在同一含义下不能把该根的归属改判为相反结论。个别根此刻是否有感受，是另一个命题。

完整性出现在“对每一份完整说明”的量化中。
`ExperienceCriteria.Completeness.satisfiableForAnyStipulatedReality` 还对每个给定现实
构造出一份这样的说明。若另一理论用不同谓词表达“内在”或“异本体”，
`ExperienceCriteria.intrinsicConclusionWithReading` 列出将结论转译过去所需的含义对应。

首页的“无条件”针对上述构成归属定理。后文还检验其他命题，各自所用的参数和前提见其定理签名。
例如，关于真正虚无的 `ConsciousnessTrueVoid.FromExperience.cgtvFromExperience` 还量化了终局角色的判准。
凡在同一含义下真正否定核心命题的解释，均由 `SICIRefutation.excludesFamily` 排除。关于竞争主张能否与
一份完整说明同时成立，见 `SICIRefutation.refutedIffObstruction` 和 `SICIRefutation.arbitraryClaimRefutedIff`。
-/


/-! ## 核心审计（CoreAudit_Lean419.lean） -/


/-
《一场从未发生又不断燃烧的梦》的核心审计。
依据 2026-09-22 版附录 R5、R8、C1–C2、C17A、98A，以及 MPSG、UCSRT、AMWAN、DRACS、MACS 和 CW-LAMWAN。
本节将论证拆成接口定理，分别列出从一个谓词推到另一个谓词所用的局部前提。
后文的直接证明 fromExperienceDirect 以体验判据和构成链定义归属，读者可在该定理签名中核对它的输入。
本节使用 Lean 4.19.0 核验，无新增全局公理或证明占位。
Lean 的 `Prop` 用于元语言，FDE 的对象层真值另行表示。
-/
namespace DreamAudit

universe u v w z

section Ontology
variable {Root : Type u} {Ground : Type v} {Quale : Type w}

-- BCSR 的语义资格只负责判定给定根基满足相应角色。整个论域有独立的定义。
theorem bcsr (g : Ground) (ActualExperience : Quale → Prop)
    (CompleteReality APTR ConsciousGround : Ground → Prop)
    (SemanticSourceCert Criterion : Prop)
    (q : Quale) (hq : ActualExperience q) (hg : CompleteReality g)
    (semantic : SemanticSourceCert) (criterion : Criterion)
    (aptr : ActualExperience q → CompleteReality g → APTR g)
    (bridge : SemanticSourceCert → APTR g → Criterion → ConsciousGround g) :
    ConsciousGround g :=
  bridge semantic (aptr hq hg) criterion

-- C1 使用现实资格、CGRC、内在构成责任和 ORC。
theorem sici1a (g : Ground)
    (ActualRoot RQ Internal : Root → Prop)
    (Registered : Root → Ground → Prop)
    (Truthmaker : Root → Root → Prop)
    (Complete ConsciousGround : Ground → Prop)
    (hg : Complete g) (cg : ConsciousGround g)
    (rootRQ : ∀ r, ActualRoot r → RQ r)
    (cgrc : ∀ r, RQ r → Complete g → Registered r g)
    (wcrc : ∀ r h, ActualRoot r → Truthmaker h r → Registered h g)
    (orc : ∀ r, Registered r g →
      (∀ h, Truthmaker h r → Registered h g) → ConsciousGround g → Internal r) :
    ∀ r, ActualRoot r → Internal r := by
  intro r hr
  exact orc r (cgrc r (rootRQ r hr) hg) (fun h ht => wcrc r h hr ht) cg

-- C2 显式重构了排除独立异本体类型所需的证书条件。
-- 这是一个实质性的接口条件。集合成员关系本身只说明已被收录。
theorem sici1b (g : Ground) (ActualRoot Alien : Root → Prop)
    (Registered : Root → Ground → Prop) (Truthmaker : Root → Root → Prop)
    (wcrc : ∀ r h, ActualRoot r → Truthmaker h r → Registered h g)
    (alienCertificate : ∀ r, Alien r → ∃ h, Truthmaker h r ∧ ¬ Registered h g) :
    ∀ r, ActualRoot r → ¬ Alien r := by
  intro r hr ha
  obtain ⟨h, ht, hn⟩ := alienCertificate r ha
  exact hn (wcrc r h hr ht)

theorem noIndependentAlien (ActualRoot Internal Alien : Root → Prop)
    (a : ∀ r, ActualRoot r → Internal r)
    (b : ∀ r, ActualRoot r → ¬ Alien r) :
    ¬ ∃ r, ActualRoot r ∧ (¬ Internal r ∨ Alien r) := by
  intro hx
  obtain ⟨r, hr, h⟩ := hx
  cases h with
  | inl hn => exact hn (a r hr)
  | inr ha => exact b r hr ha

-- 这个简化的谓词模型允许一项无当前感受的支撑与两条 SICI 结论同时成立，因此 SICI-2 仍需独立推导。
example : ∃ ActualRoot Internal Alien Feels : Unit → Prop,
    (∀ r, ActualRoot r → Internal r) ∧
    (∀ r, ActualRoot r → ¬ Alien r) ∧
    (∃ r, ActualRoot r ∧ ¬ Feels r) := by
  exact ⟨fun _ => True, fun _ => True, fun _ => False, fun _ => False,
    (fun _ _ => True.intro), (fun _ _ h => h), ⟨(), True.intro, fun h => h⟩⟩
end Ontology

section Shadow
variable {X : Type u} {Axis : Type v}

def Top (qualified : X → Axis → X → Prop) (ge : Axis → X → X → Prop)
    (x : X) (p : Axis) (y : X) : Prop :=
  qualified x p y ∧ ∀ z, qualified x p z → ge p y z

def ValidAxis (qualified : X → Axis → X → Prop) (ge : Axis → X → X → Prop)
    (Declared Fixed : Axis → Prop) (Typed : X → Axis → Prop)
    (x : X) (p : Axis) : Prop :=
  Declared p ∧ Typed x p ∧ (∃ y, qualified x p y) ∧ Fixed p ∧
  (∀ y z, qualified x p y → qualified x p z → ge p y z ∨ ge p z y) ∧
  (∃ y, Top qualified ge x p y)

-- MPSG 的可达性条件保证最高候选存在。
-- 此处用全比较关系对原书的 Max/Top 规则作专门化建模。
theorem mpsg (qualified : X → Axis → X → Prop) (ge : Axis → X → X → Prop)
    (Declared Fixed : Axis → Prop) (Typed : X → Axis → Prop)
    (Real Nontrivial : X → Prop) (x : X) (p : Axis)
    (_hr : Real x) (_hn : Nontrivial x)
    (h : ValidAxis qualified ge Declared Fixed Typed x p) :
    ∃ y, Top qualified ge x p y :=
  h.2.2.2.2.2

-- UCSRT 和 RealityShadowActuality 要求真实的构成性差异。
theorem realShadow (Real Nontrivial : X → Prop)
    (Structural Constitutive RealConstitutive Operative : X → X → Prop)
    (x : X) (hr : Real x) (hn : Nontrivial x)
    (difference : ∃ s, Structural s x ∧ Constitutive s x)
    (ucsrt : ∀ s, Real x → Nontrivial x → Structural s x → Constitutive s x →
      RealConstitutive s x)
    (a3 : ∀ s, RealConstitutive s x → Operative s x) :
    ∃ s, Operative s x := by
  obtain ⟨s, hs, hc⟩ := difference
  exact ⟨s, a3 s (ucsrt s hr hn hs hc)⟩
end Shadow

section Saturation
variable {Candidate : Type u} {Mode : Type v} {Carrier : Type w}

def StrictZero (Determinate Owner : Candidate → Prop) : Prop :=
  ∀ f, Determinate f → ¬ Owner f

def CountWitness (Holds : Mode → Carrier → Prop) (m : Mode) (n : Nat) : Prop :=
  ∃ f : Fin (n+1) → Carrier,
    (∀ i j, f i = f j → i = j) ∧ (∀ i, Holds m (f i))

def Actual (Holds : Mode → Carrier → Prop) (m : Mode) : Prop :=
  ∃ c, Holds m c

-- 这是 RAS 在可计数情形下的投影。不可计数的模态与不可能状态的标记各自需要声明可准入性和实际化规则。
def RAScount (Registered : Mode → Prop) (Holds : Mode → Carrier → Prop) : Prop :=
  ∀ m, Registered m → ∀ n, CountWitness Holds m n

theorem countImpliesActual (Holds : Mode → Carrier → Prop) (m : Mode)
    (h : CountWitness Holds m 0) : Actual Holds m := by
  obtain ⟨f, _, hf⟩ := h
  exact ⟨f ⟨0, Nat.zero_lt_succ 0⟩, hf ⟨0, Nat.zero_lt_succ 0⟩⟩

-- R5.1 的 A 方向要求 EWP 提供一个已经登记、且确实被排除的标记。
theorem rasToZero (Determinate Owner : Candidate → Prop)
    (Registered : Mode → Prop) (Holds : Mode → Carrier → Prop)
    (ewp : ∀ f, Determinate f → Owner f → ∃ m, Registered m ∧ ¬ Actual Holds m)
    (ras : RAScount Registered Holds) : StrictZero Determinate Owner := by
  intro f hd ho
  obtain ⟨m, hm, hna⟩ := ewp f hd ho
  exact hna (countImpliesActual Holds m (ras m hm 0))

-- R5.1 的 B 方向重构了关键条件 BoundRealityCondition。
-- 一旦严格零的账本中某一有限数量缺少见证，该缺欠须具备真实上界的资格。
-- 这一步承担超出 StrictZero 定义的推导责任。A2/A3 与计数语义进一步分别提供见证。
theorem zeroToRAS (Determinate Owner : Candidate → Prop)
    (Registered : Mode → Prop) (Holds : Mode → Carrier → Prop)
    (QualifiedBound OperativeCountShadow : Mode → Nat → Prop)
    (brc : ∀ m n, Registered m → StrictZero Determinate Owner →
      ¬ CountWitness Holds m n → QualifiedBound m n)
    (shadow : ∀ m n, QualifiedBound m n → OperativeCountShadow m n)
    (countSemantics : ∀ m n, OperativeCountShadow m n → CountWitness Holds m n)
    (sz : StrictZero Determinate Owner) : RAScount Registered Holds := by
  intro m hm n
  cases Classical.em (CountWitness Holds m n) with
  | inl h => exact h
  | inr h => exact countSemantics m n (shadow m n (brc m n hm sz h))

theorem szRasIff (Determinate Owner : Candidate → Prop)
    (Registered : Mode → Prop) (Holds : Mode → Carrier → Prop)
    (ewp : ∀ f, Determinate f → Owner f → ∃ m, Registered m ∧ ¬ Actual Holds m)
    (QualifiedBound OperativeCountShadow : Mode → Nat → Prop)
    (brc : ∀ m n, Registered m → StrictZero Determinate Owner →
      ¬ CountWitness Holds m n → QualifiedBound m n)
    (shadow : ∀ m n, QualifiedBound m n → OperativeCountShadow m n)
    (countSemantics : ∀ m n, OperativeCountShadow m n → CountWitness Holds m n) :
    StrictZero Determinate Owner ↔ RAScount Registered Holds :=
  ⟨zeroToRAS Determinate Owner Registered Holds QualifiedBound OperativeCountShadow
    brc shadow countSemantics,
   rasToZero Determinate Owner Registered Holds ewp⟩

-- 独立反模型。没有候选拥有排他的终极所有权，但一个真实登记的模态仍然没有载体。该模型只覆盖 A2–A8 的部分条件。
example : StrictZero (fun (_ : Unit) => True) (fun _ => False) ∧
    ¬ Actual (fun (_ : Unit) (_ : Unit) => False) () := by
  constructor
  · intro _ _ h; exact h
  · intro h; obtain ⟨_, hf⟩ := h; exact hf

-- FDE 使用对象层真值。元逻辑的否定与 fdeNeg 由不同的运算表示。
structure FDE where
  pos : Bool
  neg : Bool

def fdeNeg (p : FDE) : FDE := ⟨p.neg, p.pos⟩
def fdeAnd (p q : FDE) : FDE := ⟨p.pos && q.pos, p.neg || q.neg⟩
def fdeOr (p q : FDE) : FDE := ⟨p.pos || q.pos, p.neg && q.neg⟩
def Designated (p : FDE) : Prop := p.pos = true

-- P 及其对象层否定均可以取指定值，同时 Q 仍可为非指定值。
theorem fdeNonExplosion : ∃ p q : FDE,
    Designated p ∧ Designated (fdeNeg p) ∧ ¬ Designated q := by
  refine ⟨⟨true,true⟩, ⟨false,false⟩, rfl, rfl, ?_⟩
  unfold Designated
  decide
end Saturation

section Worldfold
variable {Content : Type u} {Mode : Type v} {World : Type w} {Grammar : Type z}
variable {Carrier : Type u}

-- 句法是否可形成与其指称是否成立，分别给出条件。
theorem universalPhysicalWorldfold (Manifest : Content → Prop)
    (physicalMode : Content → Mode)
    (ModeExpression WellFormed Addressable Registered : Mode → Prop)
    (Holds : Mode → Carrier → Prop)
    (IndependentPhysical : World → Prop) (localGrammar : World → Grammar)
    (Literal : World → Grammar → Content → Prop)
    (formation : ∀ p, Manifest p → ModeExpression (physicalMode p) ∧
      WellFormed (physicalMode p) ∧ Addressable (physicalMode p))
    (a7 : ∀ m, ModeExpression m → WellFormed m → Addressable m → Registered m)
    (ras : RAScount Registered Holds)
    (denotation : ∀ p, Actual Holds (physicalMode p) →
      ∃ W, IndependentPhysical W ∧ Literal W (localGrammar W) p) :
    ∀ p, Manifest p → ∃ W, IndependentPhysical W ∧ Literal W (localGrammar W) p := by
  intro p hp
  obtain ⟨he, hw, ha⟩ := formation p hp
  have hr := a7 (physicalMode p) he hw ha
  exact denotation p (countImpliesActual Holds (physicalMode p) (ras _ hr 0))
end Worldfold

section LogicAudit
variable {L : Type u} {F : Type v} {D : Type w}

def RQETC (RTC Cert Exclusive RQ : L → F → Prop) (l : L) (f : F) : Prop :=
  RTC l f ∧ Cert l f ∧ Exclusive l f ∧ RQ l f

-- QDL 与 TDD 对抽象参数给出的对象逻辑进行推导。分类讨论借用 Lean 的经典元语言，对象逻辑仍采用其自身的真值规则。
theorem tdd (RTC Cert Exclusive RQ Nontrivial Boundary NoAdequate : L → F → Prop)
    (Difference : D → L → F → Prop)
    (qdl : ∀ l f, RQ l f → Nontrivial l f → ∃ d, Difference d l f)
    (boundary : ∀ l f d, Difference d l f → Boundary l f)
    (trivial : ∀ l f, RQETC RTC Cert Exclusive RQ l f →
      ¬ Nontrivial l f → NoAdequate l f) :
    ∀ l f, RQETC RTC Cert Exclusive RQ l f → Boundary l f ∨ NoAdequate l f := by
  intro l f h
  cases Classical.em (Nontrivial l f) with
  | inl hn =>
    obtain ⟨d, hd⟩ := qdl l f h.2.2.2 hn
    exact Or.inl (boundary l f d hd)
  | inr hn => exact Or.inr (trivial l f h hn)

theorem uclNE (ActualSystem : L → Prop)
    (RTC Cert Exclusive RQ Boundary NoAdequate AFI : L → F → Prop)
    (dilemma : ∀ l f, RQETC RTC Cert Exclusive RQ l f → Boundary l f ∨ NoAdequate l f)
    (noBoundaryImmunity : ∀ l f, Boundary l f → ¬ AFI l f)
    (noEmptyImmunity : ∀ l f, NoAdequate l f → ¬ AFI l f) :
    ∀ l f, ActualSystem l → RQETC RTC Cert Exclusive RQ l f → ¬ AFI l f := by
  intro l f _ h
  cases dilemma l f h with
  | inl hb => exact noBoundaryImmunity l f hb
  | inr hn => exact noEmptyImmunity l f hn

-- CULU 对所给逻辑系统类型全称量化。证明适用于满足该接口的系统。
theorem culu (ActualSystem Capable Counterexample : L → Prop)
    (RTC Cert Exclusive RQ AFI : L → F → Prop)
    (capableRegistered : ∀ l, Capable l → ActualSystem l)
    (ucl : ∀ l f, ActualSystem l → RQETC RTC Cert Exclusive RQ l f → ¬ AFI l f)
    (counterexampleRequiresClaim : ∀ l, Counterexample l → Capable l) :
    ∀ l, (Capable l → ∀ f, RQETC RTC Cert Exclusive RQ l f → ¬ AFI l f) ∧
      (¬ Capable l → ¬ Counterexample l) := by
  intro l
  constructor
  · intro hc f h; exact ucl l f (capableRegistered l hc) h
  · intro hc hce; exact hc (counterexampleRequiresClaim l hce)
end LogicAudit

section TerminalRoot
variable {R : Type u} {L : Type v} {G : Type w}

-- RTOB 与 RET 通过正面区别性承诺进入审计，无需对象化与不可对象化的排中假设。这些谓词都用于同一角色的审计。
theorem rtob (CompleteTerminalization : L → R → G → Prop)
    (Positive Objectifiable Named Eligible : R → Prop)
    (positive : ∀ l r g, CompleteTerminalization l r g → Positive r)
    (pdor : ∀ r, Positive r → Objectifiable r)
    (tob : ∀ l r g, CompleteTerminalization l r g → Objectifiable r → Named r)
    (nrf : ∀ r, Named r → Objectifiable r → ¬ Eligible r) :
    ∀ l r g, CompleteTerminalization l r g → ¬ Eligible r := by
  intro l r g h
  have ho := pdor r (positive l r g h)
  exact nrf r (tob l r g h ho) ho

theorem ret (Rival : R → G → Prop) (Positive Objectifiable Eligible : R → Prop)
    (rivalPositive : ∀ r g, Rival r g → Positive r)
    (pdor : ∀ r, Positive r → Objectifiable r)
    (nrfRival : ∀ r g, Rival r g → Objectifiable r → ¬ Eligible r) :
    ∀ g, ¬ ∃ r, Rival r g ∧ Eligible r := by
  intro g h
  obtain ⟨r, hr, he⟩ := h
  exact nrfRival r g hr (pdor r (rivalPositive r g hr)) he

def RootTerminalProfile (NoAlien NoOwner NoFloor Withdraw : Prop) : Prop :=
  NoAlien ∧ NoOwner ∧ NoFloor ∧ Withdraw

def TrueVoidRootMode (NoAlien NoOwner NoFloor Withdraw : Prop) : Prop :=
  (NoAlien ∧ NoOwner ∧ NoFloor) ∧ Withdraw

-- CGTV-RM 给出角色层面的等价关系。四项条件的成立各自需要证明。
theorem cgtvRoleEquiv (a b c d : Prop) :
    RootTerminalProfile a b c d ↔ TrueVoidRootMode a b c d := by
  constructor
  · intro h; exact ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩
  · intro h; exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩

theorem cgtvEstablished (a b c d : Prop) (ha : a) (hb : b) (hc : c) (hd : d) :
    TrueVoidRootMode a b c d :=
  (cgtvRoleEquiv a b c d).mp ⟨ha,hb,hc,hd⟩

-- IPSC 和 STLB 使用两个独立证书。第二证书需要结构性终局失败，普通不可证明只说明当前证明缺失。
theorem ipsc (Given NonObjectifiable : G → Prop)
    (TerminalCertified Violation Withdraw Boundary : R → G → Prop)
    (g : G) (first : Given g) (nonobj : NonObjectifiable g)
    (stlb : ∀ p, TerminalCertified p g → NonObjectifiable g → Violation p g)
    (burn : ∀ p, Violation p g → Withdraw p g ∧ Boundary p g)
    (incompatible : ∀ p, Withdraw p g → ¬ TerminalCertified p g) :
    Given g ∧ ¬ ∃ p, TerminalCertified p g := by
  refine ⟨first, ?_⟩
  intro h
  obtain ⟨p,hp⟩ := h
  exact incompatible p (burn p (stlb p hp nonobj)).1 hp

-- 在 NeverHappened 中，从证书失败推到终极出生资格的撤回需要显式的桥接条件。
theorem neverHappened (Form CertifiedBirth UltimateBirth : R → Prop)
    (failure : ∀ r, Form r → ¬ CertifiedBirth r)
    (birthCertificationBridge : ∀ r, UltimateBirth r → CertifiedBirth r) :
    ∀ r, Form r → ¬ UltimateBirth r := by
  intro r hf hb
  exact failure r hf (birthCertificationBridge r hb)
end TerminalRoot

section Affect
variable {A : Type u} {Q : Type v} {R : Type w} {W : Type z}
variable {M : Type u} {Member : Type v}

-- 本节的 qualitativeAncestry 使用局部前提 genesisSource，它为每个在场的质感提供一个来源见证。
theorem qualitativeAncestry (Primitive : A → Prop) (Presence : Q → Prop)
    (Ancestry : A → Q → Prop)
    (genesisSource : ∀ q, Presence q → ∃ a, Primitive a ∧ Ancestry a q)
    (q : Q) (hq : Presence q) : ∃ a, Primitive a ∧ Ancestry a q :=
  genesisSource q hq

def AG (Grounding : A → Q → W → Prop) (w : W) : Prop :=
  ∃ q a, Grounding a q w

def Chain (Grounding : A → Q → W → Prop) (Stab : Q → R → W → Prop)
    (Realization : Q → R → M → W → Prop) (a : A) (q : Q) (r : R) (m : M) (w : W) : Prop :=
  Grounding a q w ∧ Stab q r w ∧ Realization q r m w

-- AMWAN 的物质谓词独立于感性谓词。
theorem amwan (ActualMaterial Theatre : M → W → Prop)
    (Grounding : A → Q → W → Prop) (Stab : Q → R → W → Prop)
    (Realization : Q → R → M → W → Prop)
    (amtb : ∀ m w, ActualMaterial m w → Theatre m w)
    (aca : ∀ m w, Theatre m w → ∃ q a r, Chain Grounding Stab Realization a q r m w) :
    ∀ m w, ActualMaterial m w → AG Grounding w := by
  intro m w hm
  obtain ⟨q,a,r,h⟩ := aca m w (amtb m w hm)
  exact ⟨q,a,h.1⟩

theorem cwLamwan (ActualMaterial : M → W → Prop) (Grounding : A → Q → W → Prop)
    (LocalFormation : Member → W → Prop)
    (am : ∀ m w, ActualMaterial m w → AG Grounding w)
    (cwmi : ∀ x w, LocalFormation x w → ∃ m, ActualMaterial m w) :
    ∀ w, ¬ AG Grounding w → ∀ x, ¬ LocalFormation x w := by
  intro w hn x hx
  obtain ⟨m,hm⟩ := cwmi x w hx
  exact hn (am m w hm)

-- DRACS 要求独立给出角色个体化与实现，再使用已授权的构成优先关系的传递性。论证链本身只给出各项之间的联系。
theorem dracs (Grounding : A → Q → W → Prop)
    (Individuation : A → R → W → Prop) (Realizer : M → R → Q → W → Prop)
    (DirectedAR : A → R → W → Prop) (DirectedRM : R → M → W → Prop)
    (DirectedAM : A → M → W → Prop)
    (a : A) (q : Q) (r : R) (m : M) (w : W)
    (ha : Grounding a q w) (hi : Individuation a r w) (hm : Realizer m r q w)
    (ar : Grounding a q w → Individuation a r w → DirectedAR a r w)
    (rm : Realizer m r q w → DirectedRM r m w)
    (trans : DirectedAR a r w → DirectedRM r m w → DirectedAM a m w) :
    DirectedAM a m w :=
  trans (ar ha hi) (rm hm)

-- MACS 汇合独立的必要性证书与定向来源证书。
theorem macs (Necessary DirectedSource : M → W → Prop)
    (m : M) (w : W) (n : Necessary m w) (d : DirectedSource m w) :
    DirectedSource m w ∧ Necessary m w := ⟨d,n⟩

-- 此处证明理性角色依赖感性，作用域限于该角色。
theorem noAffectNoGuardian (AffectPresent : W → Prop) (GuardianRole : R → W → Prop)
    (roleSource : ∀ r w, GuardianRole r w → AffectPresent w) :
    ∀ w, ¬ AffectPresent w → ∀ r, ¬ GuardianRole r w := by
  intro w hn r hr
  exact hn (roleSource r w hr)
end Affect

section NarrativeAndLove
variable {Form : Type u} {Ground : Type v}

-- PNMT 显式给出最小叙事桥与运作角色桥。
theorem pnmt (NonUltimate Objectifiable Manifest Proto Role Operative : Form → Prop)
    (Grounded : Form → Ground → Prop) (PCG : Ground → Prop)
    (x : Form) (g : Ground) (hn : NonUltimate x) (ho : Objectifiable x)
    (hm : Manifest x) (hg : Grounded x g) (hc : PCG g)
    (nbmin : Objectifiable x → Manifest x → Proto x)
    (role : Proto x → Role x) (mor : Role x → Manifest x → Operative x) :
    NonUltimate x ∧ Proto x ∧ Operative x ∧ Grounded x g ∧ PCG g := by
  have hp := nbmin ho hm
  exact ⟨hn, hp, mor (role hp) hm, hg, hc⟩

-- CNMT 的强版本要求意识面满足单独的证明级资格。
theorem cnmt (PhenomenalNarrative : Form → Ground → Prop)
    (PCG FullBridgeSetCA ConsciousAspect : Ground → Prop)
    (x : Form) (g : Ground) (hn : PhenomenalNarrative x g)
    (hc : PCG g) (hb : FullBridgeSetCA g)
    (bridge : PCG g → FullBridgeSetCA g → ConsciousAspect g) :
    PhenomenalNarrative x g ∧ ConsciousAspect g :=
  ⟨hn, bridge hc hb⟩

inductive ManifestGrammar where
  | love
  | pain

structure CoreReading (BLP : Type u) where
  core : BLP
  grammar : ManifestGrammar

def CoreSame {BLP : Type u} (a b : CoreReading BLP) : Prop :=
  a.core = b.core ∧ a.grammar ≠ b.grammar

-- Love* 与 Pain* 是同一个已假定的 BLP 角色的两套语法。
-- 结论是两种表述共同指向该角色，作用域限于这一语义关系。
theorem lovePainCore {BLP : Type u} (b : BLP) :
    CoreSame (⟨b, ManifestGrammar.love⟩ : CoreReading BLP)
      ⟨b, ManifestGrammar.pain⟩ := by
  constructor
  · rfl
  · intro h; cases h

-- 识别爱需要对照。爱已经在场只给出其中一个条件。
theorem loveRecognitionContrast (Recognized Contrast : Form → Prop)
    (crdn : ∀ x, Recognized x → Contrast x) :
    ∀ x, ¬ Contrast x → ¬ Recognized x := by
  intro x h hc
  exact h (crdn x hc)
end NarrativeAndLove

-- 这是计数投影的无限一致性模型。每个模态都有自己按自然数编号的载体。
theorem infiniteCarrierModel {Mode : Type u} :
    RAScount (fun (_ : Mode) => True)
      (fun (m : Mode) (c : Mode × Nat) => c.1 = m) := by
  intro m _ n
  refine ⟨fun i => (m, i.val), ?_, ?_⟩
  · intro i j h
    apply Fin.ext
    exact congrArg Prod.snd h
  · intro i; rfl

-- 下面的核验命令针对合并后的源码。`#print axioms` 报告内核层面的公理依赖，定理签名另行列出承担实质责任的局部前提。核对时两者都需要查看。
#print axioms sici1a
#print axioms sici1b
#print axioms mpsg
#print axioms szRasIff
#print axioms universalPhysicalWorldfold
#print axioms culu
#print axioms cgtvRoleEquiv
#print axioms ipsc
#print axioms amwan
#print axioms cwLamwan
#print axioms dracs
#print axioms pnmt
#print axioms cnmt
#print axioms lovePainCore
#print axioms infiniteCarrierModel

end DreamAudit


/-! ## 第二阶段审计（CoreAudit_Stage2_Lean419.lean） -/


/-
2026-09-22 版附录的第二阶段重构，覆盖 R5.1、R5.2、C1/C2、98A、MPSG 和 Worldfold。
本节无用户声明的公理或证明占位，随合并源码一并核验。各项结论的作用域是所述形式模型。
-/
namespace DreamAuditStage2
universe u v w

section BoundAudit
variable {M : Type u}

-- 见证是在固定诊断作用域内的 n+1 个互异实际载体。
-- 此处将已定义的见证谓词抽象为参数，以单独检验逻辑依赖。
def Saturated (Registered : M → Prop) (Witness : M → Nat → Prop) : Prop :=
  ∀ m, Registered m → ∀ n, Witness m n

def BRC (Zero : Prop) (Registered : M → Prop)
    (Witness Qualified : M → Nat → Prop) : Prop :=
  ∀ m n, Registered m → Zero → ¬ Witness m n → Qualified m n

-- 如果一个实际的上界具备现实资格，而它的严格阴影也在完全相同的计数作用域内实际成立，就会与该上界矛盾。
theorem activeBoundImpossible (W Q R : Prop)
    (bound : ¬ W) (qual : Q) (a2a3 : Q → R) (a8 : R → W) : False :=
  bound (a8 (a2a3 qual))

-- 描述性的否定事实还须通过现实资格审查，才可充当有约束力的上限。
theorem zeroToSaturation (Zero : Prop) (Reg : M → Prop)
    (W Q R : M → Nat → Prop)
    (brc : BRC Zero Reg W Q)
    (a2a3 : ∀ m n, Q m n → R m n)
    (a8 : ∀ m n, R m n → W m n) :
    Zero → Saturated Reg W := by
  classical
  intro hz m hm n
  by_cases hw : W m n
  · exact hw
  · exact a8 m n (a2a3 m n (brc m n hm hz hw))

-- 依赖关系审计。在运作性阴影与计数语义给定时，BRC 的推理强度恰好等于从 Zero 推出 Saturated。
-- 这个等价关系仍允许 BRC 有独立的本体论论证。
theorem brcStrength (Zero : Prop) (Reg : M → Prop)
    (W Q R : M → Nat → Prop)
    (a2a3 : ∀ m n, Q m n → R m n)
    (a8 : ∀ m n, R m n → W m n) :
    BRC Zero Reg W Q ↔ (Zero → Saturated Reg W) := by
  constructor
  · intro hb; exact zeroToSaturation Zero Reg W Q R hb a2a3 a8
  · intro hs m n hm hz hn
    exact False.elim (hn (hs hz m hm n))

-- 这里给出无需经典双重否定消去的构造性结论。
theorem zeroToDoubleNegWitness (Zero : Prop) (Reg : M → Prop)
    (W Q R : M → Nat → Prop) (brc : BRC Zero Reg W Q)
    (a2a3 : ∀ m n, Q m n → R m n)
    (a8 : ∀ m n, R m n → W m n) :
    Zero → ∀ m, Reg m → ∀ n, ¬ ¬ W m n := by
  intro hz m hm n hn
  exact hn (a8 m n (a2a3 m n (brc m n hm hz hn)))

-- 如果每个缺失见证在没有 Zero 的情况下也具备资格，饱和结论就能独立于 Zero 得出。
-- 这个对照用于确定 StrictZero 前提具体承担的推导责任。
theorem unconditionalPromotionCollapses (Reg : M → Prop)
    (W Q R : M → Nat → Prop)
    (promote : ∀ m n, Reg m → ¬ W m n → Q m n)
    (a2a3 : ∀ m n, Q m n → R m n)
    (a8 : ∀ m n, R m n → W m n) : Saturated Reg W := by
  classical
  intro m hm n
  by_cases hw : W m n
  · exact hw
  · exact a8 m n (a2a3 m n (promote m n hm hw))

-- 另一条充分的桥接条件是，缺失计数见证意味着存在一个确定的终局所有者。该桥接条件需要独立论证。
theorem ownerPromotionSuffices (Owner : Prop) (Reg : M → Prop)
    (W : M → Nat → Prop)
    (promote : ∀ m n, Reg m → ¬ W m n → Owner)
    (zero : ¬ Owner) : Saturated Reg W := by
  classical
  intro m hm n
  by_cases hw : W m n
  · exact hw
  · exact False.elim (zero (promote m n hm hw))

-- 通用见证模型。`true` 有任意多的载体，`false` 没有载体。登记与计数的解释固定不变。
def ActualCarrier (m : Bool) (_c : Nat) : Prop := m = true

def CountWitness (m : Bool) (n : Nat) : Prop :=
  ∃ f : Fin (n+1) → Nat, (∀ i j, f i = f j → i = j) ∧
    (∀ i, ActualCarrier m (f i))

theorem populatedModeUnbounded (n : Nat) : CountWitness true n := by
  refine ⟨fun i => i.val, ?_, ?_⟩
  · intro i j h; exact Fin.ext h
  · intro _; rfl

theorem emptyModeNoWitness (n : Nat) : ¬ CountWitness false n := by
  intro h
  obtain ⟨f, _, hf⟩ := h
  have bad : false = true := hf ⟨0, Nat.zero_lt_succ n⟩
  cases bad

-- 非空的无限诊断模型。没有终局所有者，两种模态均已登记，所有实际计数阴影的蕴涵均成立。对缺席模态，该蕴涵因前件不成立而成立。
-- 此模型的 RAS 结论失败。强 BRC 排除这个模型。
theorem partialSaturationCountermodel :
    (¬ False) ∧ (∀ n, CountWitness true n) ∧
    (¬ Saturated (fun (_ : Bool) => True) CountWitness) := by
  refine ⟨(fun h => h), populatedModeUnbounded, ?_⟩
  intro hs
  exact emptyModeNoWitness 0 (hs false True.intro 0)

end BoundAudit

section ModelM0
-- R5.2 的构造性无限乘积模型，适用范围是形式一致性。
inductive EvidenceState where
  | t | f | b | n

inductive TemporalMode where
  | sim | nonsim | atemporal

def EvidenceState.support : EvidenceState → Bool × Bool
  | .t => (true, false)
  | .f => (false, true)
  | .b => (true, true)
  | .n => (false, false)

def Carrier (M : Type u) := M × EvidenceState × TemporalMode × Nat

def AtState {M : Type u} (m : M) (s : EvidenceState) (t : TemporalMode)
    (c : Carrier M) : Prop := c.1 = m ∧ c.2.1 = s ∧ c.2.2.1 = t

-- 这里显式给出见证函数，结论直接由该函数构造。
theorem m0AllCounts {M : Type u} (m : M) (s : EvidenceState)
    (t : TemporalMode) (n : Nat) :
    ∃ f : Fin (n+1) → Carrier M,
      (∀ i j, f i = f j → i = j) ∧ (∀ i, AtState m s t (f i)) := by
  refine ⟨fun i => (m,s,t,i.val), ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    exact congrArg (fun c : Carrier M => c.2.2.2) hij
  · intro i; exact ⟨rfl,rfl,rfl⟩

-- FDE 的双重支持状态同时指定 P 及其对象层否定。两者均无支持的状态不指定 Q。
theorem m0NonExplosion :
    ∃ p q : EvidenceState,
      p.support.1 = true ∧ p.support.2 = true ∧ q.support.1 = false :=
  ⟨.b,.n,rfl,rfl,rfl⟩

end ModelM0

section OntologyAudit
variable {R : Type u}

-- 这个接口分别给出 Registered 和 Internal。classify 说明在此接口中怎样用构成根据判定独立给出的 Internal。
def IntrinsicComplete (Registered : R → Prop) (Truthmaker : R → R → Prop)
    (r : R) : Prop := ∀ h, Truthmaker h r → Registered h

theorem orcViaPositiveExternalWitness
    (Registered Internal : R → Prop) (Truthmaker : R → R → Prop)
    (gConscious : Prop) (cg : gConscious)
    (classify : ∀ r, gConscious → Registered r → ¬ Internal r →
      ∃ h, Truthmaker h r ∧ ¬ Registered h) :
    ∀ r, Registered r → IntrinsicComplete Registered Truthmaker r → Internal r := by
  classical
  intro r hr hc
  by_cases hi : Internal r
  · exact hi
  · obtain ⟨h, ht, hn⟩ := classify r cg hr hi
    exact False.elim (hn (hc h ht))

-- 精确的等价关系。如果所有已登记的构成性真值承担者都在账本内，ORC 等价于要求给出确实位于账本之外的真值承担者见证。
-- 这里只在元语言中使用经典逻辑，局部体验并非前提。
theorem orcWitnessStrength
    (Registered Internal : R → Prop) (Truthmaker : R → R → Prop) :
    (∀ r, Registered r → IntrinsicComplete Registered Truthmaker r → Internal r) ↔
    (∀ r, Registered r → ¬ Internal r →
      ∃ h, Truthmaker h r ∧ ¬ Registered h) := by
  classical
  constructor
  · intro horc r hr hi
    apply Classical.byContradiction
    intro hn
    apply hi
    apply horc r hr
    intro h ht
    apply Classical.byContradiction
    intro hnr
    exact hn ⟨h, ht, hnr⟩
  · intro h r hr hc
    apply Classical.byContradiction
    intro hi
    obtain ⟨t, ht, hn⟩ := h r hr hi
    exact hn (hc t ht)

-- 两个根满足本节的 IntrinsicComplete。ConsciousKind 另定义为 r = true，故只标记其中一个根。
-- 这个例子检验这种额外分类与收录是否一致。主定理按体验判据和整条构成链定义归属。
def AllRegistered (_ : Bool) : Prop := True
def SelfTruthmaker (h r : Bool) : Prop := h = r
def ConsciousKind (r : Bool) : Prop := r = true

theorem completeLedgerMixedKind :
    (∀ r, AllRegistered r ∧ IntrinsicComplete AllRegistered SelfTruthmaker r) ∧
    (∃ r, AllRegistered r ∧ ConsciousKind r) ∧
    (∃ r, AllRegistered r ∧ ¬ ConsciousKind r) := by
  refine ⟨?_, ⟨true, True.intro, rfl⟩, ⟨false, True.intro, ?_⟩⟩
  · intro r; exact ⟨True.intro, fun _ _ => True.intro⟩
  · intro h; cases h
end OntologyAudit

section TypedWorldfold
variable {C : Type u} {W : Type v} {G : Type w}

-- A7 的句法规则允许在缺少世界见证时形成表达式。
inductive Mode (Content : Type u) where
  | ordinary : Content → Mode Content
  | physical : Content → Mode Content

-- 物理模态的语义由存在命题本身给出。原书现行方案将这一解释纳入模态定义，因而无需另外假定从不透明载体通往世界的桥接条件。
def Denote (Manifest : C → Prop) (Independent : W → Prop)
    (Grammar : W → G) (Literal : W → G → C → Prop) : Mode C → Prop
  | .ordinary c => Manifest c
  | .physical c => ∃ w, Independent w ∧ Literal w (Grammar w) c

theorem typedWorldfold (Manifest : C → Prop) (Independent : W → Prop)
    (Grammar : W → G) (Literal : W → G → C → Prop)
    (Reg : Mode C → Prop)
    (formation : ∀ c, Manifest c → Reg (.physical c))
    (actualSaturation : ∀ m, Reg m → Denote Manifest Independent Grammar Literal m) :
    ∀ c, Manifest c → ∃ w, Independent w ∧ Literal w (Grammar w) c := by
  intro c hc
  exact actualSaturation (.physical c) (formation c hc)

-- 仅有句法形成条件的反例。相关句法已经登记，普通显现也确实存在，但独立物理世界缺席。
theorem formationNotExistence :
    (∀ c : Unit, (fun (_ : Mode Unit) => True) (.physical c)) ∧
    Denote (fun (_ : Unit) => True) (fun (_ : Unit) => False)
      (fun _ => ()) (fun _ _ _ => True) (.ordinary ()) ∧
    ¬ Denote (fun (_ : Unit) => True) (fun (_ : Unit) => False)
      (fun _ => ()) (fun _ _ _ => True) (.physical ()) := by
  refine ⟨(fun _ => True.intro), True.intro, ?_⟩
  intro h
  obtain ⟨_, hfalse, _⟩ := h
  exact hfalse
end TypedWorldfold

section TerminalAudit
-- AFI 表示自动的、无框架的终局豁免。作用域内的认证与边界可以并存。
-- 要排除终局认证成功，还需证明更强的、连接边界与终局资格的条件。
theorem noAutomaticNotNoFinal :
    ∃ Claim Boundary AFI Final : Prop,
      Claim ∧ Boundary ∧ ¬ AFI ∧ Final ∧ (Boundary → ¬ AFI) := by
  exact ⟨True, True, False, True, True.intro, True.intro,
    (fun h => h), True.intro, (fun _ h => h)⟩

theorem terminalNoGo (Claim Boundary NoAdequate Final : Prop)
    (tdd : Claim → Boundary ∨ NoAdequate)
    (noBoundaryFinal : Boundary → ¬ Final)
    (noInadequateFinal : NoAdequate → ¬ Final) : Claim → ¬ Final := by
  intro hc hf
  cases tdd hc with
  | inl hb => exact noBoundaryFinal hb hf
  | inr hn => exact noInadequateFinal hn hf

-- 双证书由相互独立的在场事实和终局认证的结构性排除组成。普通不可证明无法提供其中任何一项为真的证据。
theorem twoCertificates (Given Claim Boundary NoAdequate Final : Prop)
    (given : Given) (tdd : Claim → Boundary ∨ NoAdequate)
    (noBoundaryFinal : Boundary → ¬ Final)
    (noInadequateFinal : NoAdequate → ¬ Final) : Given ∧ (Claim → ¬ Final) :=
  ⟨given, terminalNoGo Claim Boundary NoAdequate Final tdd noBoundaryFinal noInadequateFinal⟩
end TerminalAudit

section MPSGAudit
variable {A : Type u}
-- 给定非空有限列表，并且选择关系是全预序，就可以推出最高候选可达。
theorem finiteAttainment (le : A → A → Prop)
    (refl : ∀ a, le a a) (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, le a b ∨ le b a) :
    ∀ a (xs : List A), ∃ b, b ∈ a :: xs ∧ ∀ z, z ∈ a :: xs → le z b := by
  intro a xs
  induction xs generalizing a with
  | nil =>
    refine ⟨a, by simp, ?_⟩
    intro z hz
    have he : z = a := by simpa using hz
    subst z
    exact refl a
  | cons x xs ih =>
    obtain ⟨b, hb, htop⟩ := ih x
    rcases total a b with hab | hba
    · refine ⟨b, List.mem_cons_of_mem a hb, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with he | hm
      · subst z; exact hab
      · exact htop z hm
    · refine ⟨a, by simp, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with he | hm
      · subst z; exact refl a
      · exact trans z b a (htop z hm) hba

-- 无限全序可以没有达到的最大值，例如普通自然数的顺序。
theorem natNoMaximum : ¬ ∃ b : Nat, ∀ z : Nat, z ≤ b := by
  intro h
  obtain ⟨b, hb⟩ := h
  exact Nat.not_succ_le_self b (hb (Nat.succ b))
end MPSGAudit

#print axioms brcStrength
#print axioms orcWitnessStrength
#print axioms typedWorldfold
#print axioms finiteAttainment
#print axioms m0AllCounts
end DreamAuditStage2


/-! ## 第三阶段审计（CoreAudit_Stage3.lean） -/


/-
第三阶段覆盖 SCPT、GARB、MSRB、计数提升、A7 与可准入的正面状态、结构性终局证明。
依据附录第 38、48–51、62–63、561–566、579 页。
本节无用户公理或证明占位，随合并源码一并核验。
经典推理限于显式标注的定理。下文的 `Not` 表示元语言否定，FDE 的对象层否定另行表示。
-/
namespace DreamAuditStage3
universe u v w

section SCPT
variable {C : Type u} {K : Type v}

def GlobalAbsence (Manifest : C → K → Prop) (c : C) : Prop :=
  ∀ k, ¬ Manifest c k

def HasManifest (Manifest : C → K → Prop) (c : C) : Prop :=
  ∃ k, Manifest c k

-- 这个等价式可以构造性地推出。从 ¬GA 得到正向存在见证则需要额外的经典步骤。
theorem absenceIffNoWitness (Manifest : C → K → Prop) (c : C) :
    GlobalAbsence Manifest c ↔ ¬ HasManifest Manifest c := by
  constructor
  · intro h he
    obtain ⟨k, hk⟩ := he
    exact h k hk
  · intro h k hk
    exact h ⟨k, hk⟩

-- D 表示真实规定，S 表示实际构成性阴影。
-- U 显式包含所用的 AASL 或结构性阴影责任，以及构成性差异责任。
-- MSRB 采用与原意相符的元层解读，由 S 推出 ¬GA。
theorem scptWeak (Addr : C → Prop) (Manifest : C → K → Prop)
    (D S : C → Prop)
    (garb : ∀ c, Addr c → GlobalAbsence Manifest c → D c)
    (u : ∀ c, Addr c → D c → S c)
    (msrb : ∀ c, S c → ¬ GlobalAbsence Manifest c) :
    ∀ c, Addr c → ¬ ¬ HasManifest Manifest c := by
  intro c hc hn
  have ha := (absenceIffNoWitness Manifest c).2 hn
  exact (msrb c (u c hc (garb c hc ha))) ha

theorem scptClassical (Addr : C → Prop) (Manifest : C → K → Prop)
    (D S : C → Prop)
    (garb : ∀ c, Addr c → GlobalAbsence Manifest c → D c)
    (u : ∀ c, Addr c → D c → S c)
    (msrb : ∀ c, S c → ¬ GlobalAbsence Manifest c) :
    ∀ c, Addr c → HasManifest Manifest c := by
  classical
  intro c hc
  by_cases h : HasManifest Manifest c
  · exact h
  · exact False.elim (scptWeak Addr Manifest D S garb u msrb c hc h)

-- 对某个固定的可指址内容，一旦 U 和 MSRB 固定，GARB 的推理强度恰好等于构造性的非缺席结论。
theorem garbStrength (A D S : Prop) (u : D → S) (m : S → ¬ A) :
    (A → D) ↔ ¬ A := by
  constructor
  · intro g a; exact (m (u (g a))) a
  · intro h a; exact False.elim (h a)

-- 对偶的依赖审计。一旦 GARB 和 U 固定，忠实解读下的 MSRB 恰好具有推出非缺席的强度。
-- 这里确定的是依赖关系，两条形而上前提仍各自需要独立论证。
theorem msrbStrength (A D S : Prop) (g : A → D) (u : D → S) :
    (S → ¬ A) ↔ ¬ A := by
  constructor
  · intro m a; exact (m (u (g a))) a
  · intro h _; exact h

-- 证明只使用缺席分支上的桥接组合。
theorem minimalSCPT (A D S : Prop) (g : A → D) (u : A → D → S)
    (m : S → ¬ A) : ¬ A := by
  intro a
  exact (m (u a (g a))) a

end SCPT

section Countermodels

-- 实际载体的论域是非空的 Nat。普通内容在每个载体处都在场，另一种内容则处处缺席。
-- D 和 S 可以如实描述缺席及其边界，同时仍无法提供正面出现的见证。
-- 这个模型满足弱化接口。SCPT 使用的完整 MSRB 排除了它。
def Manifest (c : Bool) (_k : Nat) : Prop := c = true

def Determination (c : Bool) : Prop := GlobalAbsence Manifest c

def BoundaryShadow (c : Bool) : Prop := GlobalAbsence Manifest c

theorem presentHasWitness : HasManifest Manifest true := ⟨0, rfl⟩

theorem absentHasNoWitness : ¬ HasManifest Manifest false := by
  intro h
  obtain ⟨_, hk⟩ := h
  cases hk

theorem absentIsGlobal : GlobalAbsence Manifest false :=
  (absenceIffNoWitness Manifest false).2 absentHasNoWitness

-- GARB 与 U 均全称成立。缺席模态具有真实规定及其声明的边界，模型中缺少的是 MSRB 桥。
theorem boundaryNotActualOpposite :
    (∀ c, GlobalAbsence Manifest c → Determination c) ∧
    (∀ c, Determination c → BoundaryShadow c) ∧
    BoundaryShadow false ∧
    ¬ (∀ c, BoundaryShadow c → ¬ GlobalAbsence Manifest c) := by
  refine ⟨(fun _ h => h), (fun _ h => h), absentIsGlobal, ?_⟩
  intro m
  exact (m false absentIsGlobal) absentIsGlobal

-- 具体对照。实际状态位于 0，可与之区别的反事实候选位于 1。
-- 后者属于备选范围。即使边界关系真实成立，也无需让那个候选实际出现。
def ActualState (n : Nat) : Prop := n = 0

def Contrast (n : Nat) : Prop := n = 1

theorem contrastWithoutRealization :
    ActualState 0 ∧ Contrast 1 ∧ ¬ ActualState 1 := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  cases h

end Countermodels

section CountLift
variable {M : Type u} {C : Type v} {K : Type w}

def Saturation (Reg : M → Prop) (W : M → Nat → Prop) : Prop :=
  ∀ m, Reg m → ∀ n, W m n

-- 如果可指址语言能忠实编码每一个计数见证主张，就可将 SCPT 提升到所有有限阈值。
-- 编码条件需要单独建立。一般 SCPT 加上这一闭合条件已经充分，推导中无需 Zero 前提。
theorem scptCountLift (Reg : M → Prop) (W : M → Nat → Prop)
    (Addr : C → Prop) (Man : C → K → Prop) (encode : M → Nat → C)
    (formation : ∀ m n, Reg m → Addr (encode m n))
    (sound : ∀ m n, HasManifest Man (encode m n) → W m n)
    (scpt : ∀ c, Addr c → HasManifest Man c) : Saturation Reg W := by
  intro m hm n
  exact sound m n (scpt (encode m n) (formation m n hm))

-- 构造性对应版本。弱 SCPT 给出见证存在的双重否定。
theorem scptCountLiftWeak (Reg : M → Prop) (W : M → Nat → Prop)
    (Addr : C → Prop) (Man : C → K → Prop) (encode : M → Nat → C)
    (formation : ∀ m n, Reg m → Addr (encode m n))
    (sound : ∀ m n, HasManifest Man (encode m n) → W m n)
    (scpt : ∀ c, Addr c → ¬ ¬ HasManifest Man c) :
    ∀ m, Reg m → ∀ n, ¬ ¬ W m n := by
  intro m hm n hn
  exact scpt (encode m n) (formation m n hm) (fun h => hn (sound m n h))

-- 每项内容各有一个实际见证，仍可与缺少任意多个互异见证同时成立。
-- 原始的存在定理可以由只有一个载体的 Unit 满足。
theorem oneNotTwo :
    (∃ _c : Unit, True) ∧ ¬ (∃ a b : Unit, a ≠ b) := by
  refine ⟨⟨(), True.intro⟩, ?_⟩
  intro h
  obtain ⟨a,b,hab⟩ := h
  cases a
  cases b
  exact hab rfl

end CountLift

section Admissibility

-- 该模型描述 R5 的已登记状态之别。逐个物理字面模态的正向准入条件属于另一项要求。
inductive Status where
  | t | f | b | n

-- 第一个是基础型模态，四种状态均可准入。第二个是复合模态，仅负向状态可准入。
def Allowed (m : Bool) (s : Status) : Prop := m = true ∨ s = .f

def Positive (s : Status) : Prop := s = .t ∨ s = .b

-- 每个实际化载体都有一个自然数诊断索引。
def Realizes (m : Bool) (s : Status) (_k : Nat) : Prop := Allowed m s

def ForbiddenTokenReal (m : Bool) (s : Status) : Prop := ¬ Allowed m s

theorem everyModeHasAllowed : ∀ m, ∃ s, Allowed m s := by
  intro m
  exact ⟨.f, Or.inr rfl⟩

theorem allAllowedUnbounded : ∀ m s, Allowed m s → ∀ n : Nat,
    ∃ f : Fin (n+1) → Nat,
      (∀ i j, f i = f j → i = j) ∧ (∀ i, Realizes m s (f i)) := by
  intro m s h n
  refine ⟨fun i => i.val, ?_, ?_⟩
  · intro i j hij; exact Fin.ext hij
  · intro _; exact h

theorem forbiddenTokenNotState :
    ForbiddenTokenReal false .t ∧ ¬ (∃ k, Realizes false .t k) := by
  have h : ¬ Allowed false .t := by
    intro ha
    rcases ha with h1 | h2
    · cases h1
    · cases h2
  exact ⟨h, fun he => by obtain ⟨_, he'⟩ := he; exact h he'⟩

theorem noPositiveForSecondMode :
    ¬ (∃ s, Positive s ∧ ∃ k, Realizes false s k) := by
  intro h
  obtain ⟨s, hp, k, hr⟩ := h
  rcases hp with ht | hb
  · cases ht
    exact (forbiddenTokenNotState.2) ⟨k, hr⟩
  · cases hb
    rcases hr with h1 | h2
    · cases h1
    · cases h2

-- Worldfold 的加强抽象版本依次使用句法形成、可准入的正向状态、RAS 见证和忠实的物理解读。
-- 正向准入可能可由已声明的模态类型推出，这里把这项证明责任显式列出。
theorem worldfoldFromAdmissible {Content : Type u} {Mode : Type v}
    {World : Type w} (Manifest : Content → Prop) (physical : Content → Mode)
    (Reg : Mode → Prop) (Adm Actual : Mode → Status → Prop)
    (Ind : World → Prop) (Lit : World → Content → Prop)
    (formation : ∀ c, Manifest c → Reg (physical c))
    (positiveAdmissible : ∀ c, Manifest c → ∃ s, Positive s ∧ Adm (physical c) s)
    (ras : ∀ m s, Reg m → Adm m s → Actual m s)
    (sound : ∀ c s, Positive s → Actual (physical c) s → ∃ w, Ind w ∧ Lit w c) :
    ∀ c, Manifest c → ∃ w, Ind w ∧ Lit w c := by
  intro c hc
  obtain ⟨s, hs, ha⟩ := positiveAdmissible c hc
  exact sound c s hs (ras (physical c) s (formation c hc) ha)

-- 在 EWP 的反向推导中，被排除的见证必须与饱和所实际化的标记是同一个。
-- 若被排除的状态不可准入，更高一层的不可能性标记即使实际成立，也无法反驳该状态的缺席。
theorem reverseSameToken {Candidate : Type u} {Token : Type v}
    (Owner : Candidate → Prop) (Admitted Actual : Token → Prop)
    (ewp : ∀ f, Owner f → ∃ t, Admitted t ∧ ¬ Actual t)
    (ras : ∀ t, Admitted t → Actual t) : ∀ f, ¬ Owner f := by
  intro f hf
  obtain ⟨t, ha, he⟩ := ewp f hf
  exact he (ras t ha)

theorem reverseDifferentTokenCountermodel :
    (∀ m s, Allowed m s → ∃ k, Realizes m s k) ∧
    ForbiddenTokenReal false .t ∧ ¬ (∃ k, Realizes false .t k) :=
  ⟨fun _ _ h => ⟨0,h⟩, forbiddenTokenNotState⟩

-- 若登记所有元层命题并要求一律忠实地正面实际化，将产生不一致。
-- FDE 对象层允许一个公式在局部获得双重支持。Lean 中的 False 属于此处的元语言。
theorem unrestrictedMetaSaturationImpossible
    (Reg : Prop → Prop) (Actual : Prop → Prop)
    (registerFalse : Reg False) (sat : ∀ p, Reg p → Actual p)
    (faithful : ∀ p, Actual p → p) : False :=
  faithful False (sat False registerFalse)

end Admissibility

section TerminalAudit
variable {P : Type u}

-- STLB 的窄义证明。成功的终局化必须既实现对象化，又保有终局资格。
-- 对不可对象化的根基，这两项条件冲突。这一角色冲突作为明确的条件给出，早于证明失败。
theorem terminalNoGo (NonObj : Prop) (Final Obj License : P → Prop)
    (ground : NonObj)
    (successObj : ∀ p, Final p → Obj p)
    (successLicense : ∀ p, Final p → License p)
    (stlb : ∀ p, NonObj → Obj p → ¬ License p) : ∀ p, ¬ Final p := by
  intro p h
  exact (stlb p ground (successObj p h)) (successLicense p h)

-- 终局资格撤回后，独立的第一证书依然成立。
theorem twoCertificates (First NonObj : Prop) (Final Obj License : P → Prop)
    (first : First) (ground : NonObj)
    (successObj : ∀ p, Final p → Obj p)
    (successLicense : ∀ p, Final p → License p)
    (stlb : ∀ p, NonObj → Obj p → ¬ License p) : First ∧ (∀ p, ¬ Final p) :=
  ⟨first, terminalNoGo NonObj Final Obj License ground successObj successLicense stlb⟩

-- 逆向推导有反例，因为缺少终局证明可能源于证明系统不完备。
-- 这个接口模型中，第一证书成立，不可对象化为假，成功证明的谓词没有实例。
-- 该模型用于说明证明失败本身无法建立完整 STLB 所需的本体条件。
theorem failureNotNonObjectifiable :
    True ∧ (∀ _p : Unit, ¬ False) ∧ ¬ False :=
  ⟨True.intro, fun _ h => h, fun h => h⟩

end TerminalAudit

end DreamAuditStage3


/-! ## R5.1 上界资格审计（R51_BoundQualification_Audit.lean） -/


/-
范围限于 R5.1（第 50–51 页）及 F.1（第 563 页）中的一个固定已登记、可计数的模态、状态、作用域及一个界值。
sz 表示没有排他终局所有者，W 表示至少 n+1 个实际见证。
G 表示界值约束完整现实，Q 表示上界具有现实资格，S 表示可起作用的严格计数阴影。
G 是独立的谓词，描述性的计数结果另行表示。
-/
namespace R51

theorem operativeBridgeWithExtraStep
    (Z W G Q S : Prop)
    (fromInventory : Z → ¬ W → G)
    (qualify : G → Q) (shadow : Q → S) (realize : S → W) :
    Z → ¬ ¬ W := by
  intro zero absent
  exact absent (realize (shadow (qualify (fromInventory zero absent))))

theorem operativeBridgeClassical
    (Z W G Q S : Prop)
    (fromInventory : Z → ¬ W → G)
    (qualify : G → Q) (shadow : Q → S) (realize : S → W) :
    Z → W := by
  classical
  intro zero
  exact Classical.byContradiction (operativeBridgeWithExtraStep
    Z W G Q S fromInventory qualify shadow realize zero)

-- 后续桥接条件固定时，额外步骤与目标结论具有同等的推理强度。这个等价关系本身无法判定原文的论证是否循环。
theorem strengthOfInventoryStep
    (Z W G Q S : Prop)
    (qualify : G → Q) (shadow : Q → S) (realize : S → W) :
    (Z → ¬ W → G) ↔ (Z → ¬ ¬ W) := by
  constructor
  · intro step
    exact operativeBridgeWithExtraStep Z W G Q S step qualify shadow realize
  · intro result zero absent
    exact False.elim (result zero absent)

-- 即使不使用严格零，后续关系也排除了这样一种可运作的支配性上限，它在同一作用域内还真实地穷尽所有载体。
-- 描述性的有限清单仍可成立。
theorem noGoverningTrueCap
    (W G Q S : Prop)
    (qualify : G → Q) (shadow : Q → S) (realize : S → W) :
    ¬ (G ∧ ¬ W) := by
  intro h
  exact h.2 (realize (shadow (qualify h.1)))

section Example
-- 实际载体只有一个，同时可以表示一个尚未实例化的结构扩展。该扩展是否实际成立或在形而上层面可能，均未作假定。
def Actual (b : Bool) : Prop := b = false
def StructurallyEligible (_ : Bool) : Prop := True
def Zero : Prop := ∀ _ : Unit, ¬ False
def TwoActual : Prop := ∃ x y, Actual x ∧ Actual y ∧ x ≠ y
def Governs : Prop := False
def Qualified : Prop := False
def Shadow : Prop := False

theorem hasOneCarrier : ∃ x, Actual x := ⟨false, rfl⟩

theorem eligibleButUnrealized : ∃ x, StructurallyEligible x ∧ ¬ Actual x := by
  refine ⟨true, True.intro, ?_⟩
  intro h
  cases h

theorem noTwoCarriers : ¬ TwoActual := by
  rintro ⟨x, y, hx, hy, hne⟩
  exact hne (hx.trans hy.symm)

theorem qualifiedShadowRulesAllowBareFiniteCensus :
    Zero ∧ (Governs → Qualified) ∧ (Qualified → Shadow) ∧
      (Shadow → TwoActual) ∧ ¬ TwoActual ∧ ¬ Governs := by
  exact ⟨(fun _ h => h), (fun h => h), (fun h => h),
    (fun h => False.elim h), noTwoCarriers, (fun h => h)⟩

theorem counterexampleToInventoryStep :
    ¬ (Zero → ¬ TwoActual → Governs) := by
  intro step
  exact step (fun _ h => h) noTwoCarriers

end Example
end R51

#print axioms R51.operativeBridgeWithExtraStep
#print axioms R51.operativeBridgeClassical
#print axioms R51.strengthOfInventoryStep
#print axioms R51.noGoverningTrueCap
#print axioms R51.hasOneCarrier
#print axioms R51.eligibleButUnrealized
#print axioms R51.noTwoCarriers
#print axioms R51.qualifiedShadowRulesAllowBareFiniteCensus
#print axioms R51.counterexampleToInventoryStep


/-! ## 带类型的计数阴影（R51_TypedCountShadow.lean） -/


/-
依据附录 R5.1 第 2–6 步（第 50–51 页）、UCSRT（第 561–562 页）和 F.1（第 563 页）。
索引 σ 固定模态、局部状态和诊断作用域。每个 σ 处的计数采用经典逻辑，FDE 对象层否定采用自身语义。
-/
namespace R51Typed

def CountMore {S C : Type} (ActualState : S → C → Prop) (σ : S) (n : Nat) : Prop :=
  ∃ f : Fin (n + 1) → C, (∀ i j, f i = f j → i = j) ∧ ∀ i, ActualState σ (f i)

inductive CountClaim where
  | atMost (n : Nat)
  | moreThan (n : Nat)

def PosActual {S C : Type} (ActualState : S → C → Prop) (σ : S) :
    CountClaim → Prop
  | .atMost n => ¬ CountMore ActualState σ n
  | .moreThan n => CountMore ActualState σ n

-- A8 展开这个主张本身正向实际成立的含义，区别于仅提到这项主张。
theorem a8 {S C : Type} (A : S → C → Prop) (σ : S) (n : Nat) :
    PosActual A σ (.moreThan n) ↔
      ∃ f : Fin (n + 1) → C, (∀ i j, f i = f j → i = j) ∧ ∀ i, A σ (f i) :=
  Iff.rfl

-- 反事实的测试组合用于诊断，实际见证须另行给出。
def Cut (n k : Nat) : Bool := decide (k ≤ n)
def DropContrast (_n _k : Nat) : Bool := true

-- 移除区别性的一面会改变同一界值对测试组合的分类。该组合是否实际发生仍须另行判断。
theorem cutoffChangesUnderRemoval (n : Nat) :
    Cut n n = true ∧ Cut n (n + 1) = false ∧
      DropContrast n n = DropContrast n (n + 1) := by
  constructor
  · simp [Cut]
  · constructor
    · simp [Cut]
    · rfl

-- 这里在计数轴上具体构造结构性对照。
def Contrast (n : Nat) : Prop :=
  Cut n n = true ∧ Cut n (n + 1) = false ∧
    DropContrast n n = DropContrast n (n + 1)

-- 这里只应用一般的 A2/A3 型规则。确立真实的对照后，可得一般的、未按具体模态赋型的运作性阴影。
theorem generalRulesDeliverOperative {S : Type}
    (Qual RealShadow Operative : S → Nat → Prop)
    (a2 : ∀ σ n, Qual σ n → Contrast n → RealShadow σ n)
    (a3 : ∀ σ n, RealShadow σ n → Operative σ n) :
    ∀ σ n, Qual σ n → Operative σ n := by
  intro σ n h
  exact a3 σ n (a2 σ n h (cutoffChangesUnderRemoval n))

-- 这是 F.1 的确切用法。要求阴影在同一个索引下以正向 moreThan 主张的方式起作用。
-- 若计数专用的 RealOperative 依此定义，这一步就是类型与语义的核验责任。
theorem r51CountForward {S C : Type}
    (A : S → C → Prop) (Registered CountApplicable : S → Prop)
    (Zero : Prop) (Qual RealShadow Operative : S → Nat → Prop)
    (gapQualifies : ∀ σ n, Zero → Registered σ → CountApplicable σ →
      ¬ CountMore A σ n → Qual σ n)
    (a2 : ∀ σ n, Qual σ n → Contrast n → RealShadow σ n)
    (a3 : ∀ σ n, RealShadow σ n → Operative σ n)
    (f1CountReading : ∀ σ n, CountApplicable σ → Operative σ n →
      PosActual A σ (.moreThan n)) :
    Zero → ∀ σ, Registered σ → CountApplicable σ → ∀ n, CountMore A σ n := by
  classical
  intro zero σ reg cnt n
  apply Classical.byContradiction
  intro missing
  have h := generalRulesDeliverOperative Qual RealShadow Operative a2 a3 σ n
    (gapQualifies σ n zero reg cnt missing)
  exact missing ((a8 A σ n).mp (f1CountReading σ n cnt h))

section Separation
def OneCarrier (_σ : Unit) (c : Bool) : Prop := c = false

theorem oneHasNoTwo : ¬ CountMore OneCarrier () 1 := by
  rintro ⟨f, injective, actual⟩
  have hs : f (0 : Fin 2) = f (1 : Fin 2) :=
    (actual (0 : Fin 2)).trans (actual (1 : Fin 2)).symm
  have hne : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
  exact hne (injective _ _ hs)

-- 实际化的计数区别可以表示成实际角色。一个诊断载体已经实际化，同时边界会区分一个更大的反事实测试组合。这是两项独立的事实。
def QualifiedOne (σ : Unit) (n : Nat) : Prop := PosActual OneCarrier σ (.atMost n)
def StructuralRealShadow (σ : Unit) (n : Nat) : Prop := QualifiedOne σ n ∧ Contrast n
def StructuralOperative (σ : Unit) (n : Nat) : Prop :=
  ∃ c, OneCarrier σ c ∧ Contrast n

theorem separationModel :
    (∀ σ n, QualifiedOne σ n → Contrast n → StructuralRealShadow σ n) ∧
    (∀ σ n, StructuralRealShadow σ n → StructuralOperative σ n) ∧
    QualifiedOne () 1 ∧ StructuralOperative () 1 ∧
    ¬ PosActual OneCarrier () (.moreThan 1) := by
  exact ⟨(fun _ _ q d => ⟨q,d⟩),
    (fun _ _ h => ⟨false,rfl,h.2⟩), oneHasNoTwo,
    ⟨false,rfl,cutoffChangesUnderRemoval 1⟩, oneHasNoTwo⟩

-- 这个反模型专门检验从一般结构性运作推出计数见证的步骤。F.1 的带类型强读法排除了该模型。
theorem generalOperationNotFaithfulCount :
    ¬ (∀ n, StructuralOperative () n → PosActual OneCarrier () (.moreThan n)) := by
  intro h
  exact oneHasNoTwo (h 1 ⟨false,rfl,cutoffChangesUnderRemoval 1⟩)

end Separation
end R51Typed

#print axioms R51Typed.a8
#print axioms R51Typed.cutoffChangesUnderRemoval
#print axioms R51Typed.generalRulesDeliverOperative
#print axioms R51Typed.r51CountForward
#print axioms R51Typed.oneHasNoTwo
#print axioms R51Typed.separationModel
#print axioms R51Typed.generalOperationNotFaithfulCount


/-! ## BCSR 与 ORC 审计（BCSR_ORC_Audit.lean） -/


/- 依据附录第 37–40、74–75、81、88、432 页。范围是所列接口的审计。 -/
namespace GroundAudit
variable {R Q : Type}

def Accounts (Exp : Q → Prop) (Bearer : R → Q → Prop) (Reg : R → Prop) : Prop :=
  ∀ q, Exp q → ∃ r, Reg r ∧ Bearer r q

def ModeQualified (Exp : Q → Prop) (Bearer : R → Q → Prop)
    (Reg QualitativeRole : R → Prop) : Prop :=
  ∀ q, Exp q → ∃ r, Reg r ∧ Bearer r q ∧ QualitativeRole r

-- APTR 式的正面内容。实际体验具有被说明纳入的承载者。
theorem aptrExtract (Exp : Q → Prop) (Bearer : R → Q → Prop) (Reg : R → Prop)
    (q : Q) (actual : Exp q) (complete : Accounts Exp Bearer Reg) :
    ∃ r, Reg r ∧ Bearer r q :=
  complete q actual

-- BCSR 式的角色资格与局部的「有感受」谓词分开表示。
-- 关键的附加条件是，如何把原书意义上对实际体验的承载与根基的质感角色联系起来。
theorem roleQualification (Exp : Q → Prop) (Bearer : R → Q → Prop)
    (Reg Role : R → Prop) (complete : Accounts Exp Bearer Reg)
    (semanticCriterion : ∀ r q, Reg r → Exp q → Bearer r q → Role r) :
    ModeQualified Exp Bearer Reg Role := by
  intro q actual
  obtain ⟨r, reg, bears⟩ := aptrExtract Exp Bearer Reg q actual complete
  exact ⟨r, reg, bears, semanticCriterion r q reg actual bears⟩

def CompleteResponsibility (Reg : R → Prop) (Maker : R → R → Prop) (r : R) : Prop :=
  ∀ h, Maker h r → Reg h

-- 附录第 75 页的明确论证。一个不可删除的构成根据若处于账本之外，就与完整构成责任冲突。
theorem noExternalMaker (Reg : R → Prop) (Maker : R → R → Prop)
    (r : R) (full : CompleteResponsibility Reg Maker r) :
    ¬ ∃ h, Maker h r ∧ ¬ Reg h := by
  rintro ⟨h, makes, outside⟩
  exact outside (full h makes)

-- C2 式的用法。独立类型必须给出同一类账本外构成证书。
theorem noAlienFromCertificate (Reg Alien : R → Prop) (Maker : R → R → Prop)
    (r : R) (full : CompleteResponsibility Reg Maker r)
    (certificate : Alien r → ∃ h, Maker h r ∧ ¬ Reg h) :
    ¬ Alien r :=
  fun alien => noExternalMaker Reg Maker r full (certificate alien)

-- C1 式的用法。先确立根基的意识资格，再应用该推导。
theorem orcViaConstitutiveQualifier (GroundConscious : Prop)
    (Reg Internal : R → Prop) (Maker : R → R → Prop)
    (ground : GroundConscious)
    (externalCertificate : ∀ r, GroundConscious → Reg r → ¬ Internal r →
      ∃ h, Maker h r ∧ ¬ Reg h) :
    ∀ r, Reg r → CompleteResponsibility Reg Maker r → Internal r := by
  classical
  intro r reg full
  exact Classical.byContradiction (fun outside =>
    noExternalMaker Reg Maker r full (externalCertificate r ground reg outside))

section Models
def Registered (_ : Bool) : Prop := True
def Experiences (_ : Unit) : Prop := True
def Bears (r : Bool) (_ : Unit) : Prop := r = true
def Kind (r : Bool) : Prop := r = true
def Makers (h r : Bool) : Prop := h = r

-- 模型中只保留最低限度的账本收录。更强的 BookCriterionC0C1 的成立与否需要另行检验。
theorem bookkeepingNotQualification :
    Accounts Experiences Bears Registered ∧
      ¬ ModeQualified Experiences Bears Registered (fun _ => False) := by
  refine ⟨(fun _ _ => ⟨true, True.intro, rfl⟩), ?_⟩
  intro qualified
  obtain ⟨_, _, _, impossible⟩ := qualified () True.intro
  exact impossible

-- Kind 只标记 true，两个根及其根据却都已登记。这个模型检验“有一个具备 Kind 的承载者”
-- 能否推出“所有已登记根都具备 Kind”。这里的 Kind 是另行指定的谓词。
theorem qualifiedLedgerNotAllRoots :
    ModeQualified Experiences Bears Registered Kind ∧
    (∀ r, Registered r ∧ CompleteResponsibility Registered Makers r) ∧
    (∃ r, Registered r ∧ ¬ Kind r) := by
  refine ⟨(fun _ _ => ⟨true, True.intro, rfl, rfl⟩),
    (fun _ => ⟨True.intro, fun _ _ => True.intro⟩),
    ⟨false, True.intro, ?_⟩⟩
  intro h
  cases h

end Models
end GroundAudit

#print axioms GroundAudit.aptrExtract
#print axioms GroundAudit.roleQualification
#print axioms GroundAudit.noExternalMaker
#print axioms GroundAudit.noAlienFromCertificate
#print axioms GroundAudit.orcViaConstitutiveQualifier
#print axioms GroundAudit.bookkeepingNotQualification
#print axioms GroundAudit.qualifiedLedgerNotAllRoots


/-! ## C2 本体资格（C2_OnticQualification.lean） -/


/-
依据附录 C1–C2（第 74–75 页）、Q10–13（第 88 页）与 NCR（第 160、430–432 页）。
本节审核资格条件。有关经历过的行为的论点在判断层面表示，其指称对象的类型另行审计。
-/
namespace C2Audit
variable {R : Type}

def PositiveFile (PositiveType Birth IndependentResponsibility : R → Prop)
    (Maker : R → R → Prop) (r : R) : Prop :=
  PositiveType r ∧ Birth r ∧ IndependentResponsibility r ∧ ∃ h, Maker h r

def Full (Reg : R → Prop) (Maker : R → R → Prop) : Prop :=
  ∀ r h, Reg r → Maker h r → Reg h

def Eligible (Reg : R → Prop) (Maker : R → R → Prop) (Pos : R → Prop)
    (r : R) : Prop :=
  Reg r ∧ Pos r ∧ ∃ h, Maker h r ∧ ¬ Reg h

-- 在判断层否定某种类型，仍缺少独立类型的正面证书。
theorem bareDenialNoFile
    (Denied PositiveType Birth Responsibility : R → Prop)
    (Maker : R → R → Prop) (r : R) (_d : Denied r) (noCert : ¬ PositiveType r) :
    ¬ PositiveFile PositiveType Birth Responsibility Maker r :=
  fun submitted => noCert submitted.1

-- 即使所有可用判断均以体验为中介，其指称对象属于何种类型仍需要桥接论证。
theorem experienceMediatedJudgmentNotOnticResult :
    ∃ Denied Experienced Independent : Unit → Prop,
      (∀ x, Denied x → Experienced x) ∧ Denied () ∧ Independent () :=
  ⟨fun _ => True, fun _ => True, fun _ => True,
    fun _ h => h, True.intro, True.intro⟩

-- 正面证书强于一个名称。要证明有构成根据位于完整账本之外，还须提供符合该条件的具体见证。
theorem noEligibleExternalFile (Reg Pos : R → Prop) (Maker : R → R → Prop)
    (closed : Full Reg Maker) :
    ∀ r, ¬ Eligible Reg Maker Pos r := by
  rintro r ⟨rr, _, h, hm, ho⟩
  exact ho (closed r h rr hm)

-- 按原书结构重构的强闭合。所需的额外条件是，实际而独立的候选必须通过复审后的资格判据。命名候选或对其性质无知，只能给出较弱的认识状态。
theorem noIndependentRival (Actual Independent Reg Pos : R → Prop)
    (Maker : R → R → Prop) (closed : Full Reg Maker)
    (surviving : ∀ r, Actual r → Independent r → Eligible Reg Maker Pos r) :
    ∀ r, Actual r → ¬ Independent r :=
  fun r ar h => noEligibleExternalFile Reg Pos Maker closed r (surviving r ar h)

-- 已登记的内部支撑仍可以缺少局部的当前感受。
theorem silentSupportAllowed :
    ∃ (Reg Internal Feels : Unit → Prop),
      Reg () ∧ Internal () ∧ ¬ Feels () :=
  ⟨fun _ => True, fun _ => True, fun _ => False,
    True.intro, True.intro, fun h => h⟩

-- 一个成功的替代方案须给出正面确立、可独立成立的根基，并同时说明真实发生与质感的具体性。
-- 这里的 NCR 对全称结论提出检验条件。成功还需要另行证明。
def QualifiedNCR {Q : Type} (Actual Pos Independent : R → Prop)
    (Experience : Q → Prop) (Derives Preserves : R → Q → Prop) : Prop :=
  ∃ r q, Actual r ∧ Pos r ∧ Independent r ∧ Experience q ∧ Derives r q ∧ Preserves r q

theorem ncrFalsifiesUniversal {Q : Type}
    (Actual Pos Independent : R → Prop) (Experience : Q → Prop)
    (Derives Preserves : R → Q → Prop)
    (f : QualifiedNCR Actual Pos Independent Experience Derives Preserves) :
    ¬ (∀ r, Actual r → ¬ Independent r) := by
  intro universal
  obtain ⟨r, _, actual, _, independent, _, _, _⟩ := f
  exact universal r actual independent

end C2Audit

#print axioms C2Audit.bareDenialNoFile
#print axioms C2Audit.experienceMediatedJudgmentNotOnticResult
#print axioms C2Audit.noEligibleExternalFile
#print axioms C2Audit.noIndependentRival
#print axioms C2Audit.silentSupportAllowed
#print axioms C2Audit.ncrFalsifiesUniversal


/-! ## C2 资格推导（C2_Qualification_Derivation.lean） -/


/-
依据附录 C1/C2（第 74–75 页）与 Q13（第 88 页）。
分别处理任意狭义读法、它的扩张、复审后的闭合、复审后的意识资格及本体类型。
下文「强」表示在通过资格审计后仍绝对外在。单纯的类型差异或当前感受缺席达不到这一强度。
-/
namespace C2Derived
abbrev Ledger (R : Type) := R → Prop
variable {R : Type}

def Extends (initial candidate : Ledger R) : Prop :=
  ∀ r, initial r → candidate r

def Closed (Maker : R → R → Prop) (g : Ledger R) : Prop :=
  ∀ r h, g r → Maker h r → g h

structure Review (initial : Ledger R) (Maker : R → R → Prop)
    (Conscious : Ledger R → Prop) (g : Ledger R) : Prop where
  expands : Extends initial g
  covers : Closed Maker g
  requalified : Conscious g

def StrongClaim (initial : Ledger R) (Maker : R → R → Prop)
    (Conscious : Ledger R → Prop) (r : R) : Prop :=
  ∃ h, Maker h r ∧ ∀ g, Review initial Maker Conscious g → ¬ g h

-- C1 的第一步。如果狭义账本遗漏了一个真实的构成根据，就能证明该账本不完整。该根据的内在类型仍须另行判定。
theorem omissionDefeatsCompleteness (g : Ledger R) (Maker : R → R → Prop)
    (r h : R) (present : g r) (constitutes : Maker h r) (omitted : ¬ g h) :
    ¬ Closed Maker g :=
  fun closed => omitted (closed r h present constitutes)

-- 这里显式构造账本扩张。成员关系由有限长度的构成根据路径索引。
inductive Reach (initial : Ledger R) (Maker : R → R → Prop) : R → Prop where
  | seed {r} : initial r → Reach initial Maker r
  | add {r h} : Reach initial Maker r → Maker h r → Reach initial Maker h

theorem reachIsClosed (initial : Ledger R) (Maker : R → R → Prop) :
    Extends initial (Reach initial Maker) ∧ Closed Maker (Reach initial Maker) :=
  ⟨fun _ hr => Reach.seed hr, fun _ _ hr hm => Reach.add hr hm⟩

theorem reachIsLeast (initial g : Ledger R) (Maker : R → R → Prop)
    (includes : Extends initial g) (closed : Closed Maker g)
    (r : R) (hr : Reach initial Maker r) : g r := by
  induction hr with
  | seed h => exact includes _ h
  | add _ hm ih => exact closed _ _ ih hm

-- 推出上一处使用的确切输入条件。对同一个构成根据和同一份已通过复审的账本，强替代者必须提供仍在账外的见证。
-- 结论来自对它的两项正面承诺作逻辑消去。
theorem deriveExternalCertificate (initial g : Ledger R) (Maker : R → R → Prop)
    (Conscious : Ledger R → Prop) (r : R)
    (strong : StrongClaim initial Maker Conscious r)
    (review : Review initial Maker Conscious g) :
    ∃ h, Maker h r ∧ ¬ g h := by
  obtain ⟨h, hm, ho⟩ := strong
  exact ⟨h, hm, ho g review⟩

theorem noStrongAlienAfterReview (initial g : Ledger R) (Maker : R → R → Prop)
    (Conscious : Ledger R → Prop) (r : R) (registered : initial r)
    (review : Review initial Maker Conscious g) :
    ¬ StrongClaim initial Maker Conscious r := by
  intro rival
  obtain ⟨h, hm, ho⟩ := deriveExternalCertificate initial g Maker Conscious r rival review
  exact ho (review.covers r h (review.expands r registered) hm)

-- reachIsClosed 证明扩张对构成根据闭合。本节让 Conscious 作为任意谓词传入，
-- 所以下面的定理另取 qualification 参数，说明该谓词适用于这一扩张。
theorem noStrongAlienFromCanonicalExpansion (initial : Ledger R)
    (Maker : R → R → Prop) (Conscious : Ledger R → Prop)
    (qualification : Conscious (Reach initial Maker)) :
    ∀ r, initial r → ¬ StrongClaim initial Maker Conscious r := by
  obtain ⟨expands, covers⟩ := reachIsClosed initial Maker
  intro r present
  exact noStrongAlienAfterReview initial _ Maker Conscious r present
    ⟨expands, covers, qualification⟩

-- 新的账本能够消除外在性，同时允许其中的登记项具有不同角色或类型。弱的 Difference 条件达不到 StrongClaim 的强度。
def Seed (r : Bool) : Prop := r = true
def Maker01 (h r : Bool) : Prop := h = false ∧ r = true
def DistinguishedKind (r : Bool) : Prop := r = false

theorem distinctKindStillOccursInside :
    ¬ Seed false ∧ Reach Seed Maker01 false ∧ DistinguishedKind false := by
  refine ⟨?_, Reach.add (Reach.seed (r := true) rfl) ⟨rfl, rfl⟩, rfl⟩
  intro h
  cases h

end C2Derived

#print axioms C2Derived.omissionDefeatsCompleteness
#print axioms C2Derived.reachIsClosed
#print axioms C2Derived.reachIsLeast
#print axioms C2Derived.deriveExternalCertificate
#print axioms C2Derived.noStrongAlienAfterReview
#print axioms C2Derived.noStrongAlienFromCanonicalExpansion
#print axioms C2Derived.distinctKindStillOccursInside


/-! ## SICI 整合审计（SICI_Integrated_Audit.lean） -/


/- 依据附录第 33、37、74–75、81、88 页。siciEndToEnd 在此接口中整合 SICI-1A/B。
   Vocabulary 将意识资格及本体归属列为独立字段，BookInputs 给出字段之间的联系。
   后文的 ExperienceCriteria.Direct.fromExperienceDirect 直接使用构成定义，其签名中没有 BookInputs。 -/
namespace SICIIntegrated
abbrev Ledger (R : Type) := R → Prop

structure Vocabulary (R E : Type) where
  experience : E → Prop
  actualRoot : R → Prop
  realityQualified : R → Prop
  accountsForSpecificExperience : R → E → Prop
  intrinsicMaker : R → R → Prop
  manifestability : Ledger R → Prop
  experienciability : Ledger R → Prop
  qualitativeCapacity : Ledger R → Prop
  onticInternal : Ledger R → R → Prop
  independentAlien : Ledger R → R → Prop
  feelsNow : R → Prop

variable {R E : Type}

def APTR (v : Vocabulary R E) (g : Ledger R) : Prop :=
  (∃ e, v.experience e) ∧
  ∀ e, v.experience e → ∃ r, g r ∧ v.accountsForSpecificExperience r e

def ConsciousGround (v : Vocabulary R E) (g : Ledger R) : Prop :=
  v.manifestability g ∧ v.experienciability g ∧ v.qualitativeCapacity g

def FullResponsibility (v : Vocabulary R E) (g : Ledger R) (r : R) : Prop :=
  ∀ h, v.intrinsicMaker h r → g h

def ExternalFile (v : Vocabulary R E) (g : Ledger R) (r : R) : Prop :=
  ∃ h, v.intrinsicMaker h r ∧ ¬ g h

structure Complete (v : Vocabulary R E) (g : Ledger R) : Prop where
  experienceCoverage : ∀ e, v.experience e → ∃ r, g r ∧ v.accountsForSpecificExperience r e
  qualifiedCoverage : ∀ r, v.realityQualified r → g r
  closure : ∀ r, g r → FullResponsibility v g r

-- 在 Vocabulary 中，semanticAdequacy 把 Source 与 APTR 连接到根基的三项资格。
-- 最后两项把本接口的 onticInternal 与 independentAlien 分别联系到账本外根据。
structure BookInputs (v : Vocabulary R E) (g : Ledger R) (Source : Prop) : Prop where
  semanticSource : Source
  semanticAdequacy : Source → APTR v g →
    v.manifestability g ∧ v.experienciability g ∧ v.qualitativeCapacity g
  rootQualification : ∀ r, v.actualRoot r → v.realityQualified r
  c1 : ∀ r, ConsciousGround v g → g r → ¬ v.onticInternal g r → ExternalFile v g r
  c2 : ∀ r, ConsciousGround v g → v.actualRoot r → v.independentAlien g r → ExternalFile v g r

theorem aptrFromExperience (v : Vocabulary R E) (g : Ledger R)
    (full : Complete v g) (occurs : ∃ e, v.experience e) : APTR v g :=
  ⟨occurs, full.experienceCoverage⟩

theorem bcsr (v : Vocabulary R E) (g : Ledger R) (Source : Prop)
    (book : BookInputs v g Source) (aptr : APTR v g) : ConsciousGround v g :=
  book.semanticAdequacy book.semanticSource aptr

theorem noExternalFile (v : Vocabulary R E) (g : Ledger R) (r : R)
    (full : FullResponsibility v g r) : ¬ ExternalFile v g r := by
  rintro ⟨h, maker, absent⟩
  exact absent (full h maker)

theorem orc (v : Vocabulary R E) (g : Ledger R) (Source : Prop)
    (book : BookInputs v g Source) (ground : ConsciousGround v g)
    (r : R) (reg : g r) (full : FullResponsibility v g r) :
    v.onticInternal g r := by
  classical
  exact Classical.byContradiction (fun nonInternal =>
    noExternalFile v g r full (book.c1 r ground reg nonInternal))

theorem noAlien (v : Vocabulary R E) (g : Ledger R) (Source : Prop)
    (book : BookInputs v g Source) (ground : ConsciousGround v g)
    (r : R) (actual : v.actualRoot r) (full : FullResponsibility v g r) :
    ¬ v.independentAlien g r :=
  fun alien => noExternalFile v g r full (book.c2 r ground actual alien)

theorem siciEndToEnd (v : Vocabulary R E) (g : Ledger R) (Source : Prop)
    (occurs : ∃ e, v.experience e) (full : Complete v g) (book : BookInputs v g Source) :
    ConsciousGround v g ∧
    ∀ r, v.actualRoot r → v.onticInternal g r ∧ ¬ v.independentAlien g r := by
  have ground := bcsr v g Source book (aptrFromExperience v g full occurs)
  refine ⟨ground, ?_⟩
  intro r actual
  have reg : g r := full.qualifiedCoverage r (book.rootQualification r actual)
  have pays := full.closure r reg
  exact ⟨orc v g Source book ground r reg pays, noAlien v g Source book ground r actual pays⟩

-- 整合先前的 C2 扩张测试。可用的扩张须通过检查，同时满足 Complete 与 ConsciousGround。
def Reviewed (v : Vocabulary R E) (initial g : Ledger R) : Prop :=
  (∀ r, initial r → g r) ∧ Complete v g ∧ ConsciousGround v g

def PersistentExternal (v : Vocabulary R E) (initial : Ledger R) (r : R) : Prop :=
  ∃ h, v.intrinsicMaker h r ∧ ∀ g, Reviewed v initial g → ¬ g h

theorem reviewedExternalFile (v : Vocabulary R E) (initial g : Ledger R)
    (r : R) (review : Reviewed v initial g)
    (persistent : PersistentExternal v initial r) : ExternalFile v g r := by
  obtain ⟨h, maker, stillOutside⟩ := persistent
  exact ⟨h, maker, stillOutside g review⟩

-- C2 现在只接收原书对合格复审中绝对独立性的解释。原先要求即时给出的同账本证书改为由推导得到。
theorem siciWithReAudit (v : Vocabulary R E) (initial g : Ledger R) (Source : Prop)
    (occurs : ∃ e, v.experience e) (full : Complete v g)
    (expands : ∀ r, initial r → g r)
    (source : Source)
    (qualify : Source → APTR v g → ConsciousGround v g)
    (actualQual : ∀ r, v.actualRoot r → v.realityQualified r)
    (c1 : ∀ r, ConsciousGround v g → g r → ¬ v.onticInternal g r → ExternalFile v g r)
    (readIndependence : ∀ r, v.actualRoot r → v.independentAlien g r →
      PersistentExternal v initial r) :
    ConsciousGround v g ∧
    ∀ r, v.actualRoot r → v.onticInternal g r ∧ ¬ v.independentAlien g r := by
  apply siciEndToEnd v g Source occurs full
  refine ⟨source, qualify, actualQual, c1, ?_⟩
  intro r ground actual alien
  exact reviewedExternalFile v initial g r ⟨expands, full, ground⟩
    (readIndependence r actual alien)

def SilentModel : Vocabulary Bool Unit where
  experience := fun _ => True
  actualRoot := fun _ => True
  realityQualified := fun _ => True
  accountsForSpecificExperience := fun r _ => r = true
  intrinsicMaker := fun h r => h = r
  manifestability := fun g => g true
  experienciability := fun g => g true
  qualitativeCapacity := fun g => g true
  onticInternal := fun g r => g r
  independentAlien := fun _ _ => False
  feelsNow := fun r => r = true

def allRegistered : Ledger Bool := fun _ => True

theorem silentModelInputs :
    Complete SilentModel allRegistered ∧ BookInputs SilentModel allRegistered True := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨True.intro, ?_, ?_, ?_, ?_⟩⟩
  · intro _ _; exact ⟨true, True.intro, rfl⟩
  · intro _ _; exact True.intro
  · intro _ _ _ _; exact True.intro
  · intro _ _; exact ⟨True.intro, True.intro, True.intro⟩
  · intro _ _; exact True.intro
  · intro _ _ reg deny; exact False.elim (deny reg)
  · intro _ _ _ alien; exact False.elim alien

theorem silentRootWithSICI :
    (ConsciousGround SilentModel allRegistered ∧
      ∀ r, SilentModel.actualRoot r →
        SilentModel.onticInternal allRegistered r ∧ ¬ SilentModel.independentAlien allRegistered r) ∧
    ∃ r, SilentModel.actualRoot r ∧ ¬ SilentModel.feelsNow r := by
  refine ⟨siciEndToEnd SilentModel allRegistered True ⟨(), True.intro⟩
    silentModelInputs.1 silentModelInputs.2, ⟨false, True.intro, ?_⟩⟩
  intro h
  cases h

end SICIIntegrated
#print axioms SICIIntegrated.aptrFromExperience
#print axioms SICIIntegrated.bcsr
#print axioms SICIIntegrated.noExternalFile
#print axioms SICIIntegrated.orc
#print axioms SICIIntegrated.noAlien
#print axioms SICIIntegrated.siciEndToEnd
#print axioms SICIIntegrated.silentModelInputs
#print axioms SICIIntegrated.silentRootWithSICI

#print axioms SICIIntegrated.reviewedExternalFile
#print axioms SICIIntegrated.siciWithReAudit


/-! ## 绝对解释的不可能性（Absolute_Explanation_NoGo.lean） -/


/-
依据 EAFR-NG 及其跨作用域读法（附录第 141–142 页）、CSEC（第 77 页）与第 14 页的两个情形。
这里的「绝对」要求比原因可脱离某次体验存在更强的独立性。
「痕迹」指向解释者索引下真实的差异或联系，可以超出已测量、已报告或目前可检测的范围。
-/
namespace ExplanationAudit

variable {S X E T : Type}
def Traceless (Trace : S → T → X → Prop) (s : S) (x : X) : Prop :=
  ¬ ∃ t, Trace s t x

def Absolute (Adm : S → Prop) (Trace : S → T → X → Prop) (x : X) : Prop :=
  ∀ s, Adm s → Traceless Trace s x

def QualifiedExplanation (Trace : S → T → X → Prop)
    (Explains Difference : S → X → E → Prop) (s : S) (x : X) (e : E) : Prop :=
  ∃ t, Trace s t x ∧ Explains s x e ∧ Difference s x e

-- 这里独立于本体类型，形式化 EAFR-NG 中关于痕迹的确切推导。
theorem eafr (Trace : S → T → X → Prop)
    (Explains Difference : S → X → E → Prop) (s : S) (x : X) (e : E)
    (outside : Traceless Trace s x) :
    ¬ QualifiedExplanation Trace Explains Difference s x e := by
  rintro ⟨t, trace, _, _⟩
  exact outside ⟨t, trace⟩

theorem crossScope (Adm : S → Prop) (Trace : S → T → X → Prop)
    (Explains Difference : S → X → E → Prop) (x : X)
    (outside : Absolute Adm Trace x) :
    ¬ ∃ s e, Adm s ∧ QualifiedExplanation Trace Explains Difference s x e := by
  rintro ⟨s, e, adm, explains⟩
  exact eafr Trace Explains Difference s x e (outside s adm) explains

-- 解释关系独立给出。两项实际充分性要求均明确列出，由它们推出排除结果。
theorem nonRedundantExplanationNotAbsolute (Adm : S → Prop)
    (Trace : S → T → X → Prop) (Adequate Difference : S → X → E → Prop)
    (explanationPays : ∀ s x e, Adequate s x e → Difference s x e)
    (differenceLeaves : ∀ s x e, Difference s x e → ∃ t, Trace s t x)
    (s : S) (x : X) (e : E) (adm : Adm s) (ok : Adequate s x e) :
    ¬ Absolute Adm Trace x :=
  fun outside => outside s adm (differenceLeaves s x e (explanationPays s x e ok))

-- 同时保留体验发生的事实与具体质感。该强定理的作用域限于具备这两项责任的说明。
theorem faithfulPhenomenalExplanationNotAbsolute (Adm : S → Prop)
    (Trace : S → T → X → Prop)
    (DerivesExperience PreservesFeel Difference : S → X → E → Prop)
    (togetherPay : ∀ s x e, DerivesExperience s x e →
      PreservesFeel s x e → Difference s x e)
    (leaves : ∀ s x e, Difference s x e → ∃ t, Trace s t x)
    (s : S) (x : X) (e : E) (adm : Adm s)
    (occurrence : DerivesExperience s x e) (specificity : PreservesFeel s x e) :
    ¬ Absolute Adm Trace x :=
  nonRedundantExplanationNotAbsolute Adm Trace
    (fun a b c => DerivesExperience a b c ∧ PreservesFeel a b c)
    Difference (fun a b c h => togetherPay a b c h.1 h.2) leaves
    s x e adm ⟨occurrence, specificity⟩

-- CSEC 中的完整账本与能否检测到痕迹是两个独立的判断。
theorem relevantBasisNotOutsideCompleteLedger (Included : S → X → Prop)
    (Adequate Difference : S → X → E → Prop)
    (explanationPays : ∀ s x e, Adequate s x e → Difference s x e)
    (complete : ∀ s x e, Difference s x e → Included s x)
    (s : S) (x : X) (e : E) (ok : Adequate s x e) :
    Included s x :=
  complete s x e (explanationPays s x e ok)

theorem unobservedTraceCanBeReal :
    ∃ Trace Observed : Unit → Prop, (∃ t, Trace t) ∧ ¬ (∃ t, Observed t) :=
  ⟨fun _ => True, fun _ => False, ⟨(), True.intro⟩, fun ⟨_, h⟩ => h⟩

-- 有两种情形。候选在两种情形中都在场，目标只在其中一种发生，并且此时有真实的解释关系。
-- 不要求该次体验存在，只能建立弱于绝对外在性的独立性。
theorem weakIndependenceCompatible :
    ∃ (ExistsIn Episode : Bool → Prop) (ExplainsHere : Bool → Prop),
      (∀ s, ExistsIn s) ∧ (∃ s, ExistsIn s ∧ ¬ Episode s) ∧
      (∃ s, Episode s ∧ ExplainsHere s) :=
  ⟨fun _ => True, fun s => s = true, fun s => s = true,
    (fun _ => True.intro), ⟨false, True.intro, by decide⟩, ⟨true, rfl, rfl⟩⟩

end ExplanationAudit
#print axioms ExplanationAudit.eafr
#print axioms ExplanationAudit.crossScope
#print axioms ExplanationAudit.nonRedundantExplanationNotAbsolute
#print axioms ExplanationAudit.faithfulPhenomenalExplanationNotAbsolute
#print axioms ExplanationAudit.relevantBasisNotOutsideCompleteLedger
#print axioms ExplanationAudit.unobservedTraceCanBeReal
#print axioms ExplanationAudit.weakIndependenceCompatible


/-! ## SICI 的见证与判据（SICI_Witnessed_Criteria.lean） -/


/-
依据第 39、74–75、88、575 页，在见证层重构三项语义角色。
原文另行处理资格桥。本节将其显式重构为形式推导。
-/
namespace SICIIntegrated.Witnessed
variable {R E K : Type}

structure Roles (R E K : Type) where
  manifests : R → E → Prop
  makesExperienceAvailable : R → E → Prop
  preservesQuality : R → E → K → Prop

-- 解释档案中的一个实际发生见证可以确立相应的能力。该见证的作用域限于它所承担的角色，对所有成员当前是否有感受或能力是否无限延伸，须另作判断。
def typedVocabulary (base : Vocabulary R E) (quality : E → K)
    (w : Roles R E K) : Vocabulary R E :=
  { base with
    manifestability := fun g => ∃ r e, g r ∧ base.experience e ∧ w.manifests r e
    experienciability := fun g =>
      ∃ r e, g r ∧ base.experience e ∧ w.makesExperienceAvailable r e
    qualitativeCapacity := fun g =>
      ∃ r e, g r ∧ base.experience e ∧ w.preservesQuality r e (quality e) }

-- 局部解读仍要求构成说明针对那次实际体验及其确切的现象性质。
-- 仅在账本中提到它或预测一则报告，只能满足较弱的条件。
structure ConstitutiveReading (v : Vocabulary R E) (quality : E → K)
    (w : Roles R E K) (Source : Prop) : Prop where
  experienceFaithful : Source → ∀ r e, v.experience e →
    v.accountsForSpecificExperience r e → w.makesExperienceAvailable r e
  occurrenceIsManifest : ∀ r e, v.experience e →
    w.makesExperienceAvailable r e → w.manifests r e
  specificCharacterFaithful : Source → ∀ r e, v.experience e →
    v.accountsForSpecificExperience r e → w.preservesQuality r e (quality e)

theorem commonWitness (base : Vocabulary R E) (quality : E → K)
    (w : Roles R E K) (g : Ledger R) (Source : Prop) (source : Source)
    (reading : ConstitutiveReading base quality w Source)
    (aptr : APTR (typedVocabulary base quality w) g) :
    ∃ r e, g r ∧ base.experience e ∧ w.manifests r e ∧
      w.makesExperienceAvailable r e ∧ w.preservesQuality r e (quality e) := by
  obtain ⟨⟨e, actual⟩, coverage⟩ := aptr
  obtain ⟨r, entry, accounts⟩ := coverage e actual
  have he := reading.experienceFaithful source r e actual accounts
  exact ⟨r, e, entry, actual, reading.occurrenceIsManifest r e actual he, he,
    reading.specificCharacterFaithful source r e actual accounts⟩

theorem semanticAdequacyDerived (base : Vocabulary R E) (quality : E → K)
    (w : Roles R E K) (g : Ledger R) (Source : Prop) (source : Source)
    (reading : ConstitutiveReading base quality w Source)
    (aptr : APTR (typedVocabulary base quality w) g) :
    ConsciousGround (typedVocabulary base quality w) g := by
  obtain ⟨r, e, entry, actual, manifest, experience, feel⟩ :=
    commonWitness base quality w g Source source reading aptr
  exact ⟨⟨r,e,entry,actual,manifest⟩, ⟨r,e,entry,actual,experience⟩,
    ⟨r,e,entry,actual,feel⟩⟩

-- 重新接入原有的整合结论，原先作为整体输入的 semanticAdequacy 由前面的见证推导。
theorem siciWithWitnessedBCSR (base : Vocabulary R E) (quality : E → K)
    (w : Roles R E K) (g : Ledger R) (Source : Prop) (source : Source)
    (occurs : ∃ e, base.experience e)
    (complete : Complete (typedVocabulary base quality w) g)
    (reading : ConstitutiveReading base quality w Source)
    (actualQual : ∀ r, base.actualRoot r → base.realityQualified r)
    (c1 : ∀ r, ConsciousGround (typedVocabulary base quality w) g → g r →
      ¬ base.onticInternal g r → ExternalFile base g r)
    (c2 : ∀ r, ConsciousGround (typedVocabulary base quality w) g → base.actualRoot r →
      base.independentAlien g r → ExternalFile base g r) :
    ConsciousGround (typedVocabulary base quality w) g ∧
    ∀ r, base.actualRoot r → base.onticInternal g r ∧ ¬ base.independentAlien g r := by
  exact siciEndToEnd (typedVocabulary base quality w) g Source occurs complete
    ⟨source, (fun hs ha => semanticAdequacyDerived base quality w g Source hs reading ha),
      actualQual, c1, c2⟩

-- 即使把行为报告计入发生事实，体验的现象性质也仍需一个忠实的见证。
theorem reportAloneNotQuality :
    ∃ Report KeepsQuality : Unit → Prop,
      (∃ r, Report r) ∧ ¬ (∃ r, KeepsQuality r) :=
  ⟨fun _ => True, fun _ => False, ⟨(),True.intro⟩, (fun ⟨_, h⟩ => h)⟩

end SICIIntegrated.Witnessed
#print axioms SICIIntegrated.Witnessed.commonWitness
#print axioms SICIIntegrated.Witnessed.semanticAdequacyDerived
#print axioms SICIIntegrated.Witnessed.siciWithWitnessedBCSR
#print axioms SICIIntegrated.Witnessed.reportAloneNotQuality


/-! ## 绝对独立的作用域（Absolute_Independence_Scope.lean） -/


/-
依据附录第 14、75、77、141–142 页审计作用域。
解释关系、合格完整账本的成员资格，以及对某次体验的存在依赖分别处理。
「痕迹」指实际联系，即使当前未被检测到也可成立。
-/
namespace IndependenceScope
variable {S X E : Type}

def OneWay (Depends : S → E → X → Prop)
    (BackDepends : S → X → E → Prop) (s : S) (e : E) (x : X) : Prop :=
  Depends s e x ∧ ¬ BackDepends s x e

def AbsolutelyUnrelated (Qualified : S → Prop) (Tie : S → X → E → Prop)
    (x : X) : Prop :=
  ∀ s e, Qualified s → ¬ Tie s x e

def AlwaysOutside (Reviewed : S → Prop) (Includes : S → X → Prop) (x : X) : Prop :=
  ∀ s, Reviewed s → ¬ Includes s x

-- 排除结论覆盖全部合格的作用域，其量化范围超出单份实验报告、狭义选取的模型或当前目录。
theorem realTieRefutesAbsolute (Qualified : S → Prop) (Tie : S → X → E → Prop)
    (s : S) (x : X) (e : E) (scope : Qualified s) (tie : Tie s x e) :
    ¬ AbsolutelyUnrelated Qualified Tie x :=
  fun outside => outside s e scope tie

theorem fromPhenomenalAccount (Qualified : S → Prop)
    (OccursAsExplained PreservesCharacter Tie : S → X → E → Prop)
    (constitutive : ∀ s x e, OccursAsExplained s x e → PreservesCharacter s x e → Tie s x e)
    (s : S) (x : X) (e : E) (scope : Qualified s)
    (occurrence : OccursAsExplained s x e) (character : PreservesCharacter s x e) :
    ¬ AbsolutelyUnrelated Qualified Tie x :=
  realTieRefutesAbsolute Qualified Tie s x e scope (constitutive s x e occurrence character)

-- CSEC 路线通过把相关项纳入合格的完整账本，排除对该账本的外在性。
-- 推导依赖完整收录的条件。
theorem tieRequiresInclusion (Reviewed : S → Prop) (Includes : S → X → Prop)
    (Tie : S → X → E → Prop)
    (closure : ∀ s x e, Reviewed s → Tie s x e → Includes s x)
    (s : S) (x : X) (e : E) (review : Reviewed s) (tie : Tie s x e) :
    ¬ AlwaysOutside Reviewed Includes x :=
  fun outside => outside s review (closure s x e review tie)

section Toy
-- 两种配对情形共享同一基础，体验仅在 `true` 情形出现。
-- 在该情形中，体验依赖基础，基础则可以在体验缺席时存在，也可以缺少当前感受。
def ExistsBasis (_ : Bool) (_ : Unit) : Prop := True
def Episode (s : Bool) (_ : Unit) : Prop := s = true
def Forward (s : Bool) (_e _x : Unit) : Prop := s = true
def Backward (_ : Bool) (_x _e : Unit) : Prop := False
def Tie (s : Bool) (_x _e : Unit) : Prop := s = true
def Reviewed (_ : Bool) : Prop := True
def Included (s : Bool) (_ : Unit) : Prop := s = true
def Observed (_ : Bool) (_x _e : Unit) : Prop := False
def FeelsNow (_ : Bool) (_ : Unit) : Prop := False

theorem episodeIndependentButNotAbsolutelyUnrelated :
    (∀ s, ExistsBasis s ()) ∧ (∃ s, ExistsBasis s () ∧ ¬ Episode s ()) ∧
    OneWay Forward Backward true () () ∧ ¬ FeelsNow true () ∧
    ¬ AbsolutelyUnrelated Reviewed Tie () := by
  refine ⟨(fun _ => True.intro), ⟨false, True.intro, ?_⟩,
    ⟨rfl, fun h => h⟩, (fun h => h), ?_⟩
  · intro h
    cases h
  · exact realTieRefutesAbsolute Reviewed Tie true () () True.intro rfl

theorem aNarrowOmissionDoesNotMakeAlwaysOutside :
    ¬ Included false () ∧ ¬ AlwaysOutside Reviewed Included () := by
  refine ⟨?_, ?_⟩
  · intro h
    cases h
  · exact tieRequiresInclusion Reviewed Included Tie (fun _ _ _ _ h => h)
      true () () True.intro rfl

theorem notDetectedDoesNotMakeUnrelated :
    (∀ s, ¬ Observed s () ()) ∧ ¬ AbsolutelyUnrelated Reviewed Tie () :=
  ⟨(fun _ h => h), realTieRefutesAbsolute Reviewed Tie true () () True.intro rfl⟩

end Toy
end IndependenceScope
#print axioms IndependenceScope.realTieRefutesAbsolute
#print axioms IndependenceScope.fromPhenomenalAccount
#print axioms IndependenceScope.tieRequiresInclusion
#print axioms IndependenceScope.episodeIndependentButNotAbsolutelyUnrelated
#print axioms IndependenceScope.aNarrowOmissionDoesNotMakeAlwaysOutside
#print axioms IndependenceScope.notDetectedDoesNotMakeUnrelated


/-! ## 体验发生与独立赋值的本体谓词（Experience_Only_Audit.lean） -/


/-
本节的模型把本体内在性 `internal` 和独立异类型 `alien` 设为可以分别赋值的字段。
`bareExperienceDoesNotEntail` 的反模型保留体验事实，改变这两个字段，检验体验能否决定
如此指定的本体分类。后文 `ExperienceCriteria.Direct.fromExperienceDirect` 则按体验判据、
构成链和收录关系定义内在归属。比较两处的 `SICI` 读法时，应先核对这些谓词的定义。
-/
namespace ExperienceOnly

structure Model where
  Root : Type
  Episode : Type
  occurs : Episode → Prop
  actualRoot : Root → Prop
  registered : Root → Prop
  accounts : Root → Episode → Prop
  maker : Root → Root → Prop
  internal : Root → Prop
  alien : Root → Prop

def ExperienceFact (m : Model) : Prop := ∃ e, m.occurs e

def Covered (m : Model) : Prop :=
  (∀ e, m.occurs e → ∃ r, m.registered r ∧ m.accounts r e) ∧
  (∀ r, m.actualRoot r → m.registered r) ∧
  (∀ r h, m.registered r → m.maker h r → m.registered h)

def SICI (m : Model) : Prop :=
  ∀ r, m.actualRoot r → m.internal r ∧ ¬ m.alien r

-- 保留所有发生事实及其账本说明，仅改变有争议且被设为独立的本体谓词。`false` 与 `true` 分别编码两个根。
def shared (internal alien : Bool → Prop) : Model where
  Root := Bool
  Episode := Unit
  occurs := fun _ => True
  actualRoot := fun _ => True
  registered := fun _ => True
  accounts := fun r _ => r = true
  maker := fun h r => h = r
  internal := internal
  alien := alien

def mono : Model := shared (fun _ => True) (fun _ => False)
def other : Model := shared (fun r => r = true) (fun r => r = false)

theorem sameFactsForBoth (i a : Bool → Prop) :
    ExperienceFact (shared i a) ∧ Covered (shared i a) :=
  ⟨⟨(), True.intro⟩, (fun _ _ => ⟨true, True.intro, rfl⟩),
    (fun _ _ => True.intro), (fun _ _ _ _ => True.intro)⟩

theorem monoSICI : SICI mono :=
  fun _ _ => ⟨True.intro, fun h => h⟩

theorem otherFailsSICI : ¬ SICI other := by
  intro all
  exact (all false True.intro).2 rfl

theorem bareExperienceDoesNotEntail :
    ¬ (∀ m : Model, ExperienceFact m → SICI m) :=
  fun h => otherFailsSICI (h other (sameFactsForBoth _ _).1)

theorem bareExperienceDoesNotDisprove :
    ¬ (∀ m : Model, ExperienceFact m → ¬ SICI m) :=
  fun h => h mono (sameFactsForBoth _ _).1 monoSICI

theorem evenFullInventoryDoesNotEntail :
    ¬ (∀ m : Model, ExperienceFact m → Covered m → SICI m) :=
  fun h => otherFailsSICI (h other (sameFactsForBoth _ _).1 (sameFactsForBoth _ _).2)

-- 用显现来限定论域可以得到一个成立的定理。把未受限的实际根论域等同于这一受限论域还需要独立推导。
def ExperiencedRoot (m : Model) (r : m.Root) : Prop :=
  ∃ e, m.occurs e ∧ m.accounts r e

theorem experienceGivesExperiencedDomain (m : Model)
    (fact : ExperienceFact m) (cover : Covered m) :
    ∃ r, m.registered r ∧ ExperiencedRoot m r := by
  obtain ⟨e, actual⟩ := fact
  obtain ⟨r, reg, accounts⟩ := cover.1 e actual
  exact ⟨r, reg, e, actual, accounts⟩

-- 这是一个反例。体验论域非空，而某个实际根并不属于该论域。
theorem notEveryRootIsExperiencedHere :
    ∃ r, other.actualRoot r ∧ ¬ ExperiencedRoot other r := by
  refine ⟨false, True.intro, ?_⟩
  rintro ⟨_, _, eq⟩
  cases eq

-- 形式示例中的现象坐标与其他结构坐标可以分别变化。要确立形而上独立的类型，还须给出正面证书。
def observedQuality (w : Bool × Bool) : Bool := w.1
def structuralEffect (w : Bool × Bool) : Bool := w.2
theorem samePhenomenalDifferentStructural :
    observedQuality (true, false) = observedQuality (true, true) ∧
    structuralEffect (true, false) ≠ structuralEffect (true, true) := by
  exact ⟨rfl, by decide⟩

-- 这里把较窄的反身推理形式化。每次切实经历的体验都能提供一个发生见证，包括确实被经历到的否定行为。该结论只涉及发生事实。
def Presented (m : Model) := { e : m.Episode // m.occurs e }

theorem presentedNonemptyIffExperience (m : Model) :
    Nonempty (Presented m) ↔ ExperienceFact m := by
  constructor
  · rintro ⟨⟨e, he⟩⟩
    exact ⟨e, he⟩
  · rintro ⟨e, he⟩
    exact ⟨⟨e, he⟩⟩

theorem denialContentDoesNotEraseItsOccurrence (m : Model)
    (d : Presented m) (ContentOfDenial : Prop) (_denial : ¬ ContentOfDenial) :
    ExperienceFact m :=
  ⟨d.val, d.property⟩

end ExperienceOnly
#print axioms ExperienceOnly.sameFactsForBoth
#print axioms ExperienceOnly.monoSICI
#print axioms ExperienceOnly.otherFailsSICI
#print axioms ExperienceOnly.bareExperienceDoesNotEntail
#print axioms ExperienceOnly.bareExperienceDoesNotDisprove
#print axioms ExperienceOnly.evenFullInventoryDoesNotEntail
#print axioms ExperienceOnly.experienceGivesExperiencedDomain
#print axioms ExperienceOnly.notEveryRootIsExperiencedHere
#print axioms ExperienceOnly.samePhenomenalDifferentStructural

#print axioms ExperienceOnly.presentedNonemptyIffExperience
#print axioms ExperienceOnly.denialContentDoesNotEraseItsOccurrence


/-! ## 从体验到意识判据（Experience_To_Criteria_Proof.lean） -/


/-
依据正文第 162、169–173 页及附录 C1/C2 与 QSL。
至少一次体验实际发生是起点。另一侧是原书所说的对同一实际现实的完整说明。
根基的意识资格由该节所列判据推出。
-/
namespace ExperienceCriteria
structure Reality (E Q R : Type) where
  occurs : E → Prop
  feltAs : E → Q
  actualRoot : R → Prop
  responsibility : R → R → Prop

-- 记录可以是名称或报告，也可以同时保留实际体验及其感受特征。第二种记录还承担质感说明的责任。
structure Ledger (E Q R : Type) where
  includes : R → Prop
  record : E → Option Q

variable {E Q R : Type}

def RetainsOccurrence (l : Ledger E Q R) (e : E) : Prop :=
  ∃ q, l.record e = some q

def RetainsSpecificity (v : Reality E Q R) (l : Ledger E Q R) (e : E) : Prop :=
  l.record e = some (v.feltAs e)

def CompleteForSameReality (v : Reality E Q R) (l : Ledger E Q R) : Prop :=
  (∀ e, v.occurs e → RetainsSpecificity v l e) ∧
  (∀ r, v.actualRoot r → l.includes r) ∧
  (∀ r h, l.includes r → v.responsibility h r → l.includes h)

-- 语义由实际见证支持，作用域随相应见证确定。
def ThreeCriteria (v : Reality E Q R) (l : Ledger E Q R) : Prop :=
  (∃ e, v.occurs e) ∧
  (∃ e, v.occurs e ∧ RetainsOccurrence l e) ∧
  (∃ e, v.occurs e ∧ RetainsSpecificity v l e)

theorem removalLosesSameReality (v : Reality E Q R) (l : Ledger E Q R)
    (e : E) (h : v.occurs e) (lost : ¬ RetainsSpecificity v l e) :
    ¬ CompleteForSameReality v l :=
  fun full => lost (full.1 e h)

theorem sameWitnessPaysThree (v : Reality E Q R) (l : Ledger E Q R)
    (actual : ∃ e, v.occurs e) (complete : CompleteForSameReality v l) :
    ∃ e, v.occurs e ∧ RetainsOccurrence l e ∧ RetainsSpecificity v l e := by
  obtain ⟨e, he⟩ := actual
  have hq := complete.1 e he
  exact ⟨e, he, ⟨v.feltAs e, hq⟩, hq⟩

theorem criteriaDerived (v : Reality E Q R) (l : Ledger E Q R)
    (actual : ∃ e, v.occurs e) (complete : CompleteForSameReality v l) :
    ThreeCriteria v l := by
  obtain ⟨e, he, ho, hq⟩ := sameWitnessPaysThree v l actual complete
  exact ⟨actual, ⟨e, he, ho⟩, ⟨e, he, hq⟩⟩

def OutsideMaker (v : Reality E Q R) (l : Ledger E Q R) (r : R) : Prop :=
  ∃ h, v.responsibility h r ∧ ¬ l.includes h

theorem outsideMakerCannotPass (v : Reality E Q R) (l : Ledger E Q R)
    (complete : CompleteForSameReality v l) (r : R) (actual : v.actualRoot r) :
    ¬ OutsideMaker v l r := by
  rintro ⟨h, pays, outside⟩
  exact outside (complete.2.2 r h (complete.2.1 r actual) pays)

-- 对每份完整说明给出合取结论，各项判据均在证明中恢复。
theorem fromExperienceToScope (v : Reality E Q R)
    (actual : ∃ e, v.occurs e) :
    ∀ l, CompleteForSameReality v l →
      ThreeCriteria v l ∧ ∀ r, v.actualRoot r → ¬ OutsideMaker v l r :=
  fun l full => ⟨criteriaDerived v l actual full, outsideMakerCannotPass v l full⟩

-- 此定理把结论转译到另一套谓词。internalReading 与 alienReading 给出这次转译所需的含义对应。
theorem intrinsicConclusionWithReading (v : Reality E Q R) (l : Ledger E Q R)
    (actual : ∃ e, v.occurs e) (full : CompleteForSameReality v l)
    (Internal Alien : R → Prop)
    (internalReading : ∀ r, v.actualRoot r → ThreeCriteria v l →
      ¬ OutsideMaker v l r → Internal r)
    (alienReading : ∀ r, v.actualRoot r → Alien r → OutsideMaker v l r) :
    ∀ r, v.actualRoot r → Internal r ∧ ¬ Alien r := by
  obtain ⟨criteria, noOutside⟩ := fromExperienceToScope v actual l full
  intro r hr
  exact ⟨internalReading r hr criteria (noOutside r hr),
    fun alien => noOutside r hr (alienReading r hr alien)⟩

end ExperienceCriteria
#print axioms ExperienceCriteria.removalLosesSameReality
#print axioms ExperienceCriteria.sameWitnessPaysThree
#print axioms ExperienceCriteria.criteriaDerived
#print axioms ExperienceCriteria.outsideMakerCannotPass
#print axioms ExperienceCriteria.fromExperienceToScope
#print axioms ExperienceCriteria.intrinsicConclusionWithReading


/-! ## 规律与质感具体性（Law_And_Qualitative_Specificity.lean） -/


/-
依据正文第 169–173 页和附录第 77、240–244 页。
描述性概括、质感的决定条件、承载决定责任的本体位置，以及有独立资格的根分别处理。
结论的作用域是所述形式重构。
-/
namespace LawQuality
variable {E P Q L : Type}

def Determines (profile : E → P) (feel : E → Q) : Prop :=
  ∃ f : P → Q, ∀ e, f (profile e) = feel e

def HasQualitativeCollision (profile : E → P) (feel : E → Q) : Prop :=
  ∃ a b, profile a = profile b ∧ feel a ≠ feel b

theorem sameProfileSameFeel (profile : E → P) (feel : E → Q)
    (h : Determines profile feel) (a b : E) (shared : profile a = profile b) :
    feel a = feel b := by
  obtain ⟨f, hf⟩ := h
  exact (hf a).symm.trans ((congrArg f shared).trans (hf b))

theorem collisionDefeatsDetermination (profile : E → P) (feel : E → Q)
    (h : HasQualitativeCollision profile feel) : ¬ Determines profile feel := by
  rintro determines
  obtain ⟨a,b,hp,hq⟩ := h
  exact hq (sameProfileSameFeel profile feel determines a b hp)

-- 如果规律只是同一档案的函数，加入该规律仍无法区分两个相等的档案。
theorem summaryCannotAddSpecificity (profile : E → P) (law : P → L) (feel : E → Q)
    (h : HasQualitativeCollision profile feel) :
    ¬ Determines (fun e => (profile e, law (profile e))) feel := by
  obtain ⟨a,b,hp,hq⟩ := h
  apply collisionDefeatsDetermination _ feel
  exact ⟨a, b, congrArg (fun p => (p, law p)) hp, hq⟩

-- 精确的正面判据只对已实际化的档案作量化。
def RealizedProfile (profile : E → P) := { p : P // ∃ e, profile e = p }

def onRealized (profile : E → P) (e : E) : RealizedProfile profile :=
  ⟨profile e, ⟨e, rfl⟩⟩

theorem sufficientSummaryOnRealized (profile : E → P) (feel : E → Q)
    (constantOnProfile : ∀ a b, profile a = profile b → feel a = feel b) :
    Determines (onRealized profile) feel := by
  classical
  let chooseE : RealizedProfile profile → E := fun p => Classical.choose p.property
  refine ⟨fun p => feel (chooseE p), ?_⟩
  intro e
  apply constantOnProfile
  exact Classical.choose_spec (onRealized profile e).property

theorem faithfulSummaryDoesNotByItselfSpecifyKind :
    ∃ (profile feel : Bool → Bool) (IndependentRootCertificate : Prop),
      Determines profile feel ∧ ¬ IndependentRootCertificate :=
  ⟨id,id,False,⟨id,fun _ => rfl⟩,fun h => h⟩

-- TSLT 的各项可能性要求完整的质感说明明确指出，究竟由哪一层承担决定质感差异的责任。
inductive Location where
  | fact | primitiveIdentity | law | power | nature

def Declared (Pays : Location → Prop) : Prop := ∃ t, Pays t
def Blank (Pays : Location → Prop) : Prop := ∀ t, ¬ Pays t

theorem locatedNotBlank (Pays : Location → Prop) (whereQ : Declared Pays) :
    ¬ Blank Pays := by
  rintro blank
  obtain ⟨t,h⟩ := whereQ
  exact blank t h

-- 第 242 页提出的支配性规律终点，与此处的本体位置接口相容，证明无需另取 LGP 或 CGP 作为独立前提。
def PrimitiveLawOnly (p : Location) : Prop := p = .law

theorem lawCommitmentWithoutPowerOrNature :
    Declared PrimitiveLawOnly ∧ ¬ Blank PrimitiveLawOnly ∧
      ¬ PrimitiveLawOnly .power ∧ ¬ PrimitiveLawOnly .nature := by
  refine ⟨⟨.law,rfl⟩, locatedNotBlank _ ⟨.law,rfl⟩, ?_, ?_⟩
  · intro h; cases h
  · intro h; cases h

theorem downToNatureWithBridges (Pays : Location → Prop)
    (governing : Pays .law) (lgp : Pays .law → Pays .power)
    (cgp : Pays .power → Pays .nature) : Pays .nature :=
  cgp (lgp governing)

-- 当档案已包含现象性时，对它的摘要可能仍编码现象性。
-- 下面给出另一个具体档案，其中承载质感差异的位已经丢失。
theorem blindProfileExample :
    ¬ Determines (fun (_ : Bool) => ()) (fun x => x) := by
  apply collisionDefeatsDetermination
  exact ⟨false,true,rfl,by decide⟩

end LawQuality
#print axioms LawQuality.sameProfileSameFeel
#print axioms LawQuality.collisionDefeatsDetermination
#print axioms LawQuality.summaryCannotAddSpecificity
#print axioms LawQuality.sufficientSummaryOnRealized
#print axioms LawQuality.faithfulSummaryDoesNotByItselfSpecifyKind
#print axioms LawQuality.locatedNotBlank
#print axioms LawQuality.lawCommitmentWithoutPowerOrNature
#print axioms LawQuality.downToNatureWithBridges
#print axioms LawQuality.blindProfileExample


/-! ## ORC 的直接构成责任证明（ORC_Direct_Responsibility.lean） -/


/-
依据第 40、75、89 页对依据角色的明确解读。
证明对每个实际根给出完整的内在构成责任闭合。所有相关依据都处于同一份已由体验取得资格的说明中。
结论限于构成责任归属。
-/
namespace ExperienceCriteria.Direct
variable {E Q R : Type}

-- seed 给出从 r 到 r 的零步路径。若 r 是实际根，完整性保证账本收录它。
-- 每个 step 才使用一条实际构成关系。
inductive IntrinsicPath (v : Reality E Q R) (r : R) : R → Prop where
  | seed : IntrinsicPath v r r
  | step {a h} : IntrinsicPath v r a → v.responsibility h a → IntrinsicPath v r h

def OnticInternalByResponsibility (v : Reality E Q R) (l : Ledger E Q R)
    (r : R) : Prop :=
  ThreeCriteria v l ∧ ∀ h, IntrinsicPath v r h → l.includes h

def StrictAlienByResponsibility (v : Reality E Q R) (l : Ledger E Q R)
    (r : R) : Prop :=
  ∃ h, IntrinsicPath v r h ∧ ¬ l.includes h

theorem entireIntrinsicPathIncluded (v : Reality E Q R) (l : Ledger E Q R)
    (full : CompleteForSameReality v l) (r h : R)
    (actual : v.actualRoot r) (path : IntrinsicPath v r h) :
    l.includes h := by
  induction path with
  | seed => exact full.2.1 r actual
  | step _ maker ih => exact full.2.2 _ _ ih maker

-- 这里以构成责任定义内在归属，推导直接使用该定义。
theorem directC1 (v : Reality E Q R) (l : Ledger E Q R)
    (episode : ∃ e, v.occurs e) (full : CompleteForSameReality v l)
    (r : R) (actual : v.actualRoot r) :
    OnticInternalByResponsibility v l r :=
  ⟨criteriaDerived v l episode full, fun h path =>
    entireIntrinsicPathIncluded v l full r h actual path⟩

theorem directC2 (v : Reality E Q R) (l : Ledger E Q R)
    (full : CompleteForSameReality v l) (r : R) (actual : v.actualRoot r) :
    ¬ StrictAlienByResponsibility v l r := by
  rintro ⟨h, path, unrecorded⟩
  exact unrecorded (entireIntrinsicPathIncluded v l full r h actual path)

theorem fromExperienceDirect (v : Reality E Q R) (episode : ∃ e, v.occurs e) :
    ∀ l, CompleteForSameReality v l →
      ∀ r, v.actualRoot r →
        OnticInternalByResponsibility v l r ∧ ¬ StrictAlienByResponsibility v l r :=
  fun l full r actual => ⟨directC1 v l episode full r actual, directC2 v l full r actual⟩

-- 内部角色仍可不同。具体的非平凡构成链中，`false` 是 `true` 的构成根据。
def demoReality : Reality Unit Unit Bool where
  occurs := fun _ => True
  feltAs := fun _ => ()
  actualRoot := fun _ => True
  responsibility := fun h r => h = false ∧ r = true

def demoLedger : Ledger Unit Unit Bool :=
  ⟨fun _ => True, fun _ => some ()⟩

theorem pathCanContainADistinctMaker :
    IntrinsicPath demoReality true false ∧ (true : Bool) ≠ false := by
  exact ⟨IntrinsicPath.step IntrinsicPath.seed ⟨rfl,rfl⟩, by decide⟩

theorem directC1DoesNotForceSameKind :
    (∀ r, OnticInternalByResponsibility demoReality demoLedger r) ∧
      (∃ distinctRole : Bool → Prop, distinctRole true ∧ ¬ distinctRole false) := by
  have full : CompleteForSameReality demoReality demoLedger :=
    ⟨fun _ _ => rfl, fun _ _ => True.intro, fun _ _ _ _ => True.intro⟩
  refine ⟨fun r => directC1 demoReality demoLedger ⟨(),True.intro⟩ full r True.intro,
    ⟨fun r => r = true, rfl, ?_⟩⟩
  intro h; cases h

end ExperienceCriteria.Direct
#print axioms ExperienceCriteria.Direct.entireIntrinsicPathIncluded
#print axioms ExperienceCriteria.Direct.directC1
#print axioms ExperienceCriteria.Direct.directC2
#print axioms ExperienceCriteria.Direct.fromExperienceDirect
#print axioms ExperienceCriteria.Direct.pathCanContainADistinctMaker
#print axioms ExperienceCriteria.Direct.directC1DoesNotForceSameKind


/-! ## 完整现实定义的核验（Complete_Reality_Definition_Audit.lean） -/


/-
依据正文第 169 页与附录第 75 页，核验 Experience_To_Criteria_Proof 所用的操作性完整定义。
这里的完整性指对给定现实没有遗漏。收录额外候选或为未发生的体验填写记录也可以与该定义相容。
收录一项本身不能推出它实际存在或发生。faithfulLedger 是一份模型内的存在见证。
-/
namespace ExperienceCriteria.Completeness
variable {E Q R : Type}

def LostExperience (v : Reality E Q R) (l : Ledger E Q R) : Prop :=
  ∃ e, v.occurs e ∧ ¬ RetainsSpecificity v l e

def LostRoot (v : Reality E Q R) (l : Ledger E Q R) : Prop :=
  ∃ r, v.actualRoot r ∧ ¬ l.includes r

def LostBasis (v : Reality E Q R) (l : Ledger E Q R) : Prop :=
  ∃ r h, l.includes r ∧ v.responsibility h r ∧ ¬ l.includes h

theorem completeIffNoOmission (v : Reality E Q R) (l : Ledger E Q R) :
    CompleteForSameReality v l ↔ ¬ (LostExperience v l ∨ LostRoot v l ∨ LostBasis v l) := by
  classical
  constructor
  · intro full lost
    rcases lost with ⟨e, he, hm⟩ | ⟨r, hr, hm⟩ | ⟨r, h, hr, pays, hm⟩
    · exact hm (full.1 e he)
    · exact hm (full.2.1 r hr)
    · exact hm (full.2.2 r h hr pays)
  · intro no
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      exact Classical.byContradiction (fun missing => no (Or.inl ⟨e,he,missing⟩))
    · intro r hr
      exact Classical.byContradiction (fun missing => no (Or.inr (Or.inl ⟨r,hr,missing⟩)))
    · intro r h hr pay
      exact Classical.byContradiction (fun missing =>
        no (Or.inr (Or.inr ⟨r,h,hr,pay,missing⟩)))

-- 这是在模型中精确构造的账本，现实调查能否得到这些数据属于另一个问题。
def faithfulLedger (v : Reality E Q R) : Ledger E Q R :=
  ⟨fun _ => True, fun e => some (v.feltAs e)⟩

theorem satisfiableForAnyStipulatedReality (v : Reality E Q R) :
    ∃ l, CompleteForSameReality v l :=
  ⟨faithfulLedger v, (fun _ _ => rfl), (fun _ _ => True.intro),
    (fun _ _ _ _ => True.intro)⟩

def concrete : Reality Unit Bool Bool where
  occurs := fun _ => True
  feltAs := fun _ => true
  actualRoot := fun r => r = true
  responsibility := fun h r => h = false ∧ r = true

-- 该账本记下了体验已经发生，却记错了它的质感。
def badFeel : Ledger Unit Bool Bool := ⟨fun _ => True, fun _ => some false⟩

theorem wrongQualityAloneBreaksComplete :
    RetainsOccurrence badFeel () ∧
    LostExperience concrete badFeel ∧ ¬ LostRoot concrete badFeel ∧ ¬ LostBasis concrete badFeel ∧
    ¬ CompleteForSameReality concrete badFeel := by
  have lost : LostExperience concrete badFeel := by
    refine ⟨(),True.intro,?_⟩
    intro h; cases h
  exact ⟨⟨false,rfl⟩, lost,
    (fun ⟨_, _, no⟩ => no True.intro),
    (fun ⟨_, _, _, _, no⟩ => no True.intro),
    (fun yes => (completeIffNoOmission _ _).mp yes (Or.inl lost))⟩

def badRoot : Ledger Unit Bool Bool := ⟨fun _ => False, fun _ => some true⟩

theorem missingRootAloneBreaksComplete :
    ¬ LostExperience concrete badRoot ∧ LostRoot concrete badRoot ∧
    ¬ LostBasis concrete badRoot ∧ ¬ CompleteForSameReality concrete badRoot := by
  have lost : LostRoot concrete badRoot := ⟨true,rfl,fun h => h⟩
  exact ⟨(fun ⟨_, _, no⟩ => no rfl), lost, (fun ⟨_, _, no, _, _⟩ => no),
    (fun yes => (completeIffNoOmission _ _).mp yes (Or.inr (Or.inl lost)))⟩

def badBasis : Ledger Unit Bool Bool := ⟨fun x => x = true, fun _ => some true⟩

theorem missingBasisAloneBreaksComplete :
    ¬ LostExperience concrete badBasis ∧ ¬ LostRoot concrete badBasis ∧
    LostBasis concrete badBasis ∧ ¬ CompleteForSameReality concrete badBasis := by
  have lost : LostBasis concrete badBasis := by
    refine ⟨true,false,rfl,⟨rfl,rfl⟩,?_⟩
    intro h; cases h
  exact ⟨(fun ⟨_, _, no⟩ => no rfl), (fun ⟨_, yes, no⟩ => no yes), lost,
    (fun yes => (completeIffNoOmission _ _).mp yes (Or.inr (Or.inr lost)))⟩

theorem nonVacuousConcrete :
    (∃ e, concrete.occurs e) ∧ (∃ r, concrete.actualRoot r) ∧
    (∃ h r, h ≠ r ∧ concrete.responsibility h r) ∧
    CompleteForSameReality concrete (faithfulLedger concrete) := by
  exact ⟨⟨(),True.intro⟩, ⟨true,rfl⟩, ⟨false,true,by decide,⟨rfl,rfl⟩⟩,
    ⟨(fun _ _ => rfl), (fun _ _ => True.intro), (fun _ _ _ _ => True.intro)⟩⟩

end ExperienceCriteria.Completeness
#print axioms ExperienceCriteria.Completeness.completeIffNoOmission
#print axioms ExperienceCriteria.Completeness.satisfiableForAnyStipulatedReality
#print axioms ExperienceCriteria.Completeness.wrongQualityAloneBreaksComplete
#print axioms ExperienceCriteria.Completeness.missingRootAloneBreaksComplete
#print axioms ExperienceCriteria.Completeness.missingBasisAloneBreaksComplete
#print axioms ExperienceCriteria.Completeness.nonVacuousConcrete

/-!
# 意识与真正虚无

本节形式化《一场从未发生又不断燃烧的梦》附录 C17A 的根模式论证。
`cgtvRM` 给出基于 C1/C2 的抽象整合。构成作用域的解释依照附录 R7.1–R7.2 和第 146–147 页，通过撤去构成判准推导终局资格规则。
`FromExperience.cgtvFromExperience` 将这一解释与构成责任的直接证明接合。

使用 Lean 4.19.0 核验合并源码。

    lean Dream_Complete_Audit_ZH.lean
-/

namespace ConsciousnessTrueVoid

structure TerminalVocabulary (Logic Candidate Ground : Type) where
  actualSystem : Logic → Prop
  rtc : Logic → Candidate → Prop
  cert : Logic → Candidate → Prop
  exclusive : Logic → Candidate → Prop
  realityQualified : Logic → Candidate → Prop
  nontrivial : Logic → Candidate → Prop
  boundary : Logic → Candidate → Prop
  automaticImmunity : Logic → Candidate → Prop
  claimsExhaustiveIdentity : Candidate → Ground → Prop
  claimsExclusiveOwnership : Candidate → Ground → Prop
  admissibleRival : Candidate → Ground → Prop
  rootTerminalPredicate : Candidate → Ground → Prop
  positiveTerminalCommitment : Candidate → Prop
  determinateUse : Candidate → Prop
  distinguishableRole : Candidate → Prop
  objectifiable : Candidate → Prop
  nonObjectifiable : Candidate → Prop
  eligibleFinalGround : Candidate → Prop
  eligibleExclusiveOwner : Candidate → Ground → Prop

variable {Logic Candidate Ground Difference : Type}

structure CompleteRootTerminalization
    (t : TerminalVocabulary Logic Candidate Ground) (l : Logic) (f : Candidate)
    (g : Ground) : Prop where
  identity : t.claimsExhaustiveIdentity f g
  ownership : t.claimsExclusiveOwnership f g
  actual : t.actualSystem l
  qualification : DreamAudit.RQETC t.rtc t.cert t.exclusive t.realityQualified l f
  nontrivial : t.nontrivial l f

def TerminalObjectification (t : TerminalVocabulary Logic Candidate Ground)
    (l : Logic) (f : Candidate) (g : Ground) : Prop :=
  t.rtc l f ∧ t.exclusive l f ∧ t.claimsExhaustiveIdentity f g ∧ t.objectifiable f

def DeterminateTerminalOwner (t : TerminalVocabulary Logic Candidate Ground)
    (f : Candidate) (g : Ground) : Prop :=
  ∃ l, CompleteRootTerminalization t l f g ∧ t.eligibleFinalGround f

def NamedResidualFloor (t : TerminalVocabulary Logic Candidate Ground)
    (f : Candidate) (g : Ground) : Prop :=
  t.admissibleRival f g ∧ t.eligibleFinalGround f

def RootPredicateWithdrawal (t : TerminalVocabulary Logic Candidate Ground) (g : Ground) : Prop :=
  ∀ p, t.rootTerminalPredicate p g → ¬ t.eligibleExclusiveOwner p g

-- 每个终局承诺都在可准入的提交层面接受审计。
structure TerminalInputs (t : TerminalVocabulary Logic Candidate Ground)
    (QualificationDifference : Difference → Logic → Candidate → Prop) : Prop where
  qdl : ∀ l f, t.realityQualified l f → t.nontrivial l f →
    ∃ d, QualificationDifference d l f
  differenceMarksBoundary : ∀ l f d, QualificationDifference d l f → t.boundary l f
  noBoundaryImmunity : ∀ l f, t.actualSystem l → t.boundary l f → ¬ t.automaticImmunity l f
  exhaustiveExclusivePositive : ∀ f g, t.claimsExhaustiveIdentity f g →
    t.claimsExclusiveOwnership f g → t.positiveTerminalCommitment f
  rivalPositive : ∀ f g, t.admissibleRival f g → t.positiveTerminalCommitment f
  predicatePositive : ∀ p g, t.rootTerminalPredicate p g → t.positiveTerminalCommitment p
  positiveRole : ∀ f, t.positiveTerminalCommitment f → t.determinateUse f ∧ t.distinguishableRole f
  roleObjectifiable : ∀ f, t.determinateUse f → t.distinguishableRole f → t.objectifiable f
  nrfNamed : ∀ f g, (∃ l, TerminalObjectification t l f g) →
    t.objectifiable f → ¬ t.eligibleFinalGround f
  nrfRival : ∀ f g, t.admissibleRival f g → t.objectifiable f → ¬ t.eligibleFinalGround f
  nrfPredicate : ∀ p g, t.rootTerminalPredicate p g → t.objectifiable p →
    ¬ t.eligibleExclusiveOwner p g

variable {t : TerminalVocabulary Logic Candidate Ground}
variable {qualificationDifference : Difference → Logic → Candidate → Prop}

theorem pdor (inputs : TerminalInputs t qualificationDifference) (f : Candidate)
    (positive : t.positiveTerminalCommitment f) : t.objectifiable f := by
  obtain ⟨determinate, distinguishable⟩ := inputs.positiveRole f positive
  exact inputs.roleObjectifiable f determinate distinguishable

theorem sameLogicRtob (inputs : TerminalInputs t qualificationDifference)
    (l : Logic) (f : Candidate) (g : Ground) (claim : CompleteRootTerminalization t l f g) :
    (∃ d, qualificationDifference d l f) ∧
    ¬ t.automaticImmunity l f ∧ ¬ t.eligibleFinalGround f := by
  have difference := inputs.qdl l f claim.qualification.2.2.2 claim.nontrivial
  have boundary : t.boundary l f := by
    obtain ⟨d, qualified⟩ := difference
    exact inputs.differenceMarksBoundary l f d qualified
  have objectifiable := pdor inputs f
    (inputs.exhaustiveExclusivePositive f g claim.identity claim.ownership)
  have objectification : TerminalObjectification t l f g :=
    ⟨claim.qualification.1, claim.qualification.2.2.1, claim.identity, objectifiable⟩
  exact ⟨difference, inputs.noBoundaryImmunity l f claim.actual boundary,
    inputs.nrfNamed f g ⟨l, objectification⟩ objectifiable⟩

theorem noDeterminateOwner (inputs : TerminalInputs t qualificationDifference) (g : Ground) :
    ¬ ∃ f, DeterminateTerminalOwner t f g := by
  rintro ⟨f, l, claim, eligible⟩
  exact (sameLogicRtob inputs l f g claim).2.2 eligible

theorem noNamedFloor (inputs : TerminalInputs t qualificationDifference) (g : Ground) :
    ¬ ∃ f, NamedResidualFloor t f g :=
  DreamAudit.ret t.admissibleRival t.positiveTerminalCommitment t.objectifiable
    t.eligibleFinalGround inputs.rivalPositive (pdor inputs) inputs.nrfRival g

theorem rootWithdrawal (inputs : TerminalInputs t qualificationDifference) (g : Ground) :
    RootPredicateWithdrawal t g := by
  intro p submitted
  exact inputs.nrfPredicate p g submitted (pdor inputs p (inputs.predicatePositive p g submitted))

section ConsciousGround

variable {Experience : Type}

abbrev ConsciousTerminalVocabulary (Logic Candidate : Type) :=
  TerminalVocabulary Logic Candidate (SICIIntegrated.Ledger Candidate)

def NoIndependentAlienGroundCG (v : SICIIntegrated.Vocabulary Candidate Experience)
    (g : SICIIntegrated.Ledger Candidate) : Prop :=
  ¬ ∃ r, v.actualRoot r ∧ (¬ v.onticInternal g r ∨ v.independentAlien g r)

def RootTerminalProfileCG (v : SICIIntegrated.Vocabulary Candidate Experience)
    (t : ConsciousTerminalVocabulary Logic Candidate) (g : SICIIntegrated.Ledger Candidate) : Prop :=
  DreamAudit.RootTerminalProfile (NoIndependentAlienGroundCG v g)
    (¬ ∃ f, DeterminateTerminalOwner t f g)
    (¬ ∃ f, NamedResidualFloor t f g) (RootPredicateWithdrawal t g)

def NoExclusiveTerminalResidueCG (v : SICIIntegrated.Vocabulary Candidate Experience)
    (t : ConsciousTerminalVocabulary Logic Candidate) (g : SICIIntegrated.Ledger Candidate) : Prop :=
  NoIndependentAlienGroundCG v g ∧
  (¬ ∃ f, DeterminateTerminalOwner t f g) ∧ (¬ ∃ f, NamedResidualFloor t f g)

def TrueVoidCoreCG (v : SICIIntegrated.Vocabulary Candidate Experience)
    (t : ConsciousTerminalVocabulary Logic Candidate) (g : SICIIntegrated.Ledger Candidate) : Prop :=
  NoExclusiveTerminalResidueCG v t g ∧ RootPredicateWithdrawal t g

theorem rootModeRoleEquiv (v : SICIIntegrated.Vocabulary Candidate Experience)
    (t : ConsciousTerminalVocabulary Logic Candidate) (g : SICIIntegrated.Ledger Candidate) :
    RootTerminalProfileCG v t g ↔ TrueVoidCoreCG v t g :=
  DreamAudit.cgtvRoleEquiv (NoIndependentAlienGroundCG v g)
    (¬ ∃ f, DeterminateTerminalOwner t f g)
    (¬ ∃ f, NamedResidualFloor t f g) (RootPredicateWithdrawal t g)

def SilentRootH (v : SICIIntegrated.Vocabulary Candidate Experience)
    (t : ConsciousTerminalVocabulary Logic Candidate) (h : Candidate) : Prop :=
  v.actualRoot h ∧ t.nonObjectifiable h ∧ ¬ t.positiveTerminalCommitment h

theorem silentHNeutrality (v : SICIIntegrated.Vocabulary Candidate Experience)
    (t : ConsciousTerminalVocabulary Logic Candidate) (g : SICIIntegrated.Ledger Candidate)
    (inputs : TerminalInputs t qualificationDifference)
    (sici : ∀ r, v.actualRoot r → v.onticInternal g r ∧ ¬ v.independentAlien g r)
    (h : Candidate) (silent : SilentRootH v t h) :
    v.onticInternal g h ∧ ¬ v.independentAlien g h ∧
    ¬ DeterminateTerminalOwner t h g ∧ ¬ NamedResidualFloor t h g := by
  obtain ⟨internal, noAlien⟩ := sici h silent.1
  refine ⟨internal, noAlien, ?_, ?_⟩
  · rintro ⟨_, terminal, _⟩
    exact silent.2.2 (inputs.exhaustiveExclusivePositive h g terminal.identity terminal.ownership)
  · intro rival
    exact silent.2.2 (inputs.rivalPositive h g rival.1)

theorem cgtvRM (v : SICIIntegrated.Vocabulary Candidate Experience)
    (t : ConsciousTerminalVocabulary Logic Candidate) (g : SICIIntegrated.Ledger Candidate)
    (source : Prop) (occurs : ∃ e, v.experience e) (complete : SICIIntegrated.Complete v g)
    (book : SICIIntegrated.BookInputs v g source)
    (inputs : TerminalInputs t qualificationDifference) :
    SICIIntegrated.ConsciousGround v g ∧ TrueVoidCoreCG v t g := by
  obtain ⟨consciousGround, sici⟩ := SICIIntegrated.siciEndToEnd v g source occurs complete book
  have noAlien : NoIndependentAlienGroundCG v g :=
    DreamAudit.noIndependentAlien v.actualRoot (v.onticInternal g) (v.independentAlien g)
      (fun r actual => (sici r actual).1) (fun r actual => (sici r actual).2)
  have profile : RootTerminalProfileCG v t g :=
    ⟨noAlien, noDeterminateOwner inputs g, noNamedFloor inputs g, rootWithdrawal inputs g⟩
  exact ⟨consciousGround, (rootModeRoleEquiv v t g).mp profile⟩

end ConsciousGround

/-!
作用域测试考察某一形式在它所申请的终局角色中能否保持同一身份。
当该角色需要某项判准才能成立时，这项判准就是构成性的。
移除测试只撤去被选中的判准，其他判准仍可使用。该角色所描述的根基或体验仍可以在场。
-/
namespace ConstitutiveScope

variable {Criterion : Type}

def RetainsRole (required available : Criterion → Prop) : Prop :=
  ∀ c, required c → available c

def WithoutCriterion (removed : Criterion) : Criterion → Prop :=
  fun c => c ≠ removed

def BoundaryAt (required : Criterion → Prop) (removed : Criterion) : Prop :=
  RetainsRole required (fun _ => True) ∧
  ¬ RetainsRole required (WithoutCriterion removed)

def FrameBound (required : Criterion → Prop) : Prop :=
  ∃ removed, BoundaryAt required removed

def FrameworkIndependent (required : Criterion → Prop) : Prop :=
  ∀ removed, RetainsRole required (WithoutCriterion removed)

theorem boundaryAtRequired {required : Criterion → Prop} {c : Criterion} (hc : required c) :
    BoundaryAt required c := by
  refine ⟨fun _ _ => True.intro, ?_⟩
  intro retained
  exact retained c hc rfl

theorem frameBoundExcludesIndependence {required : Criterion → Prop} (bound : FrameBound required) :
    ¬ FrameworkIndependent required := by
  rintro independent
  obtain ⟨c, _, losesRole⟩ := bound
  exact losesRole (independent c)

-- 身份判准针对候选所申请的角色。资格判准则针对某一逻辑内部、面向现实的认证。
structure Presentation (Logic Candidate Ground Criterion : Type) where
  actualSystem : Logic → Prop
  rtc : Logic → Candidate → Prop
  cert : Logic → Candidate → Prop
  exclusive : Logic → Candidate → Prop
  realityQualified : Logic → Candidate → Prop
  qualificationCriteria : Logic → Candidate → Criterion → Prop
  identityCriteria : Candidate → Criterion → Prop
  claimExhaustiveIdentity : Candidate → Ground → Prop
  claimExclusiveOwnership : Candidate → Ground → Prop
  proposeDistinctRival : Candidate → Ground → Prop
  submitRootPredicate : Candidate → Ground → Prop
  finalGroundAdequacy : Candidate → Prop
  exclusiveOwnerAdequacy : Candidate → Ground → Prop

def Presentation.terminal (p : Presentation Logic Candidate Ground Criterion) :
    TerminalVocabulary Logic Candidate Ground where
  actualSystem := p.actualSystem
  rtc := p.rtc
  cert := p.cert
  exclusive := p.exclusive
  realityQualified := p.realityQualified
  nontrivial l f := ∃ c, p.qualificationCriteria l f c
  boundary l f := FrameBound (p.qualificationCriteria l f)
  automaticImmunity l f := FrameworkIndependent (p.qualificationCriteria l f)
  claimsExhaustiveIdentity := p.claimExhaustiveIdentity
  claimsExclusiveOwnership f g := p.claimExclusiveOwnership f g ∧ ∃ c, p.identityCriteria f c
  admissibleRival f g := p.proposeDistinctRival f g ∧ ∃ c, p.identityCriteria f c
  rootTerminalPredicate f g := p.submitRootPredicate f g ∧ ∃ c, p.identityCriteria f c
  positiveTerminalCommitment f := ∃ c, p.identityCriteria f c
  determinateUse f := ∃ c, p.identityCriteria f c
  distinguishableRole f := FrameBound (p.identityCriteria f)
  objectifiable f := FrameBound (p.identityCriteria f)
  nonObjectifiable f := ∀ c, ¬ p.identityCriteria f c
  eligibleFinalGround f := p.finalGroundAdequacy f ∧ FrameworkIndependent (p.identityCriteria f)
  eligibleExclusiveOwner f g :=
    p.exclusiveOwnerAdequacy f g ∧ FrameworkIndependent (p.identityCriteria f)

def Presentation.qualificationDifferenceAt (p : Presentation Logic Candidate Ground Criterion)
    (c : Criterion) (l : Logic) (f : Candidate) : Prop :=
  BoundaryAt (p.qualificationCriteria l f) c

theorem terminalInputs (p : Presentation Logic Candidate Ground Criterion) :
    TerminalInputs p.terminal p.qualificationDifferenceAt where
  qdl := by
    intro _ _ _ nontrivial
    obtain ⟨c, required⟩ := nontrivial
    exact ⟨c, boundaryAtRequired required⟩
  differenceMarksBoundary := fun _ _ c difference => ⟨c, difference⟩
  noBoundaryImmunity := fun _ _ _ boundary => frameBoundExcludesIndependence boundary
  exhaustiveExclusivePositive := fun _ _ _ exclusiveClaim => exclusiveClaim.2
  rivalPositive := fun _ _ rival => rival.2
  predicatePositive := fun _ _ predicate => predicate.2
  positiveRole := by
    intro _ positive
    obtain ⟨c, required⟩ := positive
    exact ⟨⟨c, required⟩, ⟨c, boundaryAtRequired required⟩⟩
  roleObjectifiable := fun _ _ distinguishable => distinguishable
  nrfNamed := fun _ _ _ bound eligible => frameBoundExcludesIndependence bound eligible.2
  nrfRival := fun _ _ _ bound eligible => frameBoundExcludesIndependence bound eligible.2
  nrfPredicate := fun _ _ _ bound eligible => frameBoundExcludesIndependence bound eligible.2

theorem cgtvWithConstitutiveScope {Experience : Type}
    (v : SICIIntegrated.Vocabulary Candidate Experience)
    (p : Presentation Logic Candidate (SICIIntegrated.Ledger Candidate) Criterion)
    (g : SICIIntegrated.Ledger Candidate) (source : Prop)
    (occurs : ∃ e, v.experience e) (complete : SICIIntegrated.Complete v g)
    (book : SICIIntegrated.BookInputs v g source) :
    SICIIntegrated.ConsciousGround v g ∧ TrueVoidCoreCG v p.terminal g :=
  cgtvRM v p.terminal g source occurs complete book (terminalInputs p)

end ConstitutiveScope

namespace FromExperience

open ExperienceCriteria

variable {E Q R Criterion : Type}

def NoIndependentAlienGround (v : Reality E Q R) (l : Ledger E Q R) : Prop :=
  ¬ ∃ r, v.actualRoot r ∧
    (¬ Direct.OnticInternalByResponsibility v l r ∨ Direct.StrictAlienByResponsibility v l r)

def TrueVoidByResponsibility (v : Reality E Q R) (l : Ledger E Q R)
    (p : ConstitutiveScope.Presentation Logic Candidate (Ledger E Q R) Criterion) : Prop :=
  DreamAudit.TrueVoidRootMode (NoIndependentAlienGround v l)
    (¬ ∃ f, DeterminateTerminalOwner p.terminal f l)
    (¬ ∃ f, NamedResidualFloor p.terminal f l) (RootPredicateWithdrawal p.terminal l)

theorem cgtvForEveryCompleteLedger (v : Reality E Q R)
    (p : ConstitutiveScope.Presentation Logic Candidate (Ledger E Q R) Criterion)
    (occurs : ∃ e, v.occurs e) (l : Ledger E Q R) (full : CompleteForSameReality v l) :
    ThreeCriteria v l ∧ TrueVoidByResponsibility v l p := by
  have sici := Direct.fromExperienceDirect v occurs l full
  have noAlien : NoIndependentAlienGround v l :=
    DreamAudit.noIndependentAlien v.actualRoot
      (Direct.OnticInternalByResponsibility v l) (Direct.StrictAlienByResponsibility v l)
      (fun r actual => (sici r actual).1) (fun r actual => (sici r actual).2)
  have terminal := ConstitutiveScope.terminalInputs p
  exact ⟨criteriaDerived v l occurs full, DreamAudit.cgtvEstablished _ _ _ _ noAlien
    (noDeterminateOwner terminal l) (noNamedFloor terminal l) (rootWithdrawal terminal l)⟩

theorem cgtvFromExperience (v : Reality E Q R)
    (p : ConstitutiveScope.Presentation Logic Candidate (Ledger E Q R) Criterion)
    (occurs : ∃ e, v.occurs e) :
    ∃ l, CompleteForSameReality v l ∧ ThreeCriteria v l ∧ TrueVoidByResponsibility v l p := by
  obtain ⟨l, full⟩ := Completeness.satisfiableForAnyStipulatedReality v
  exact ⟨l, full, cgtvForEveryCompleteLedger v p occurs l full⟩

end FromExperience
end ConsciousnessTrueVoid

#print axioms ConsciousnessTrueVoid.sameLogicRtob
#print axioms ConsciousnessTrueVoid.silentHNeutrality
#print axioms ConsciousnessTrueVoid.rootModeRoleEquiv
#print axioms ConsciousnessTrueVoid.cgtvRM
#print axioms ConsciousnessTrueVoid.ConstitutiveScope.frameBoundExcludesIndependence
#print axioms ConsciousnessTrueVoid.ConstitutiveScope.terminalInputs
#print axioms ConsciousnessTrueVoid.FromExperience.cgtvFromExperience

/-!
## 感性方向与理性稳定化

本节形式化总证明附录中 VPIR、AIRD、AGRT、LNRGN 与 LCRS 的构成论证。
目标的优先性以实际感性理想作出贡献的有限证据为依据。有限叙事由真实发生、
具有记忆、维持同一关系角色且按时间推进的过渡组成。
-/

namespace DreamAudit.AffectAndReason

universe u v w x

section PracticalReason

variable {World : Type u} {Ideal : Type v} {Goal : Type w} {Rule : Type x}

structure Practice (World : Type u) (Ideal : Type v) (Goal : Type w) (Rule : Type x) where
  activeIdeal : World → Ideal → Prop
  value : Ideal → Goal → Nat
  means : Rule → Goal → Prop
  persists : World → Goal → Option Rule → Prop

def goalWeight (value : Ideal → Goal → Nat) (goal : Goal) : List Ideal → Nat
  | [] => 0
  | ideal :: rest => value ideal goal + goalWeight value goal rest

theorem weightHasSource (value : Ideal → Goal → Nat) (goal : Goal)
    (ideals : List Ideal) (positive : 0 < goalWeight value goal ideals) :
    ∃ ideal, ideal ∈ ideals ∧ 0 < value ideal goal := by
  induction ideals with
  | nil => exact False.elim (Nat.not_lt_zero 0 positive)
  | cons first rest ih =>
    by_cases h : 0 < value first goal
    · exact ⟨first, List.mem_cons_self, h⟩
    · have zero : value first goal = 0 := Nat.eq_zero_of_not_pos h
      have restPositive : 0 < goalWeight value goal rest := by
        simpa [goalWeight, zero] using positive
      obtain ⟨source, active, weight⟩ := ih restPositive
      exact ⟨source, List.mem_cons_of_mem first active, weight⟩

def GoalPriority (p : Practice World Ideal Goal Rule) (world : World) (goal : Goal) : Prop :=
  ∃ sources : List Ideal, (∀ ideal, ideal ∈ sources → p.activeIdeal world ideal) ∧
    0 < goalWeight p.value goal sources

def PracticalRole (p : Practice World Ideal Goal Rule) (r : Rule) (world : World) (goal : Goal) : Prop :=
  p.means r goal ∧ GoalPriority p world goal

def PracticalRoleFromIdeal (p : Practice World Ideal Goal Rule)
    (r : Rule) (world : World) (goal : Goal) (ideal : Ideal) : Prop :=
  p.means r goal ∧ p.activeIdeal world ideal ∧ 0 < p.value ideal goal

def AffectPresent (p : Practice World Ideal Goal Rule) (world : World) : Prop :=
  ∃ ideal, p.activeIdeal world ideal

-- VPIR。手段可行性与目标优先性分别由规则和感性评价提供。
theorem vpir (p : Practice World Ideal Goal Rule) (r : Rule) (world : World) (goal : Goal)
    (role : PracticalRole p r world goal) :
    ∃ ideal, PracticalRoleFromIdeal p r world goal ideal := by
  obtain ⟨sources, active, positive⟩ := role.2
  obtain ⟨ideal, member, contributes⟩ := weightHasSource p.value goal sources positive
  exact ⟨ideal, role.1, active ideal member, contributes⟩

theorem practicalRoleOfIdeal (p : Practice World Ideal Goal Rule)
    (r : Rule) (world : World) (goal : Goal) (ideal : Ideal)
    (source : PracticalRoleFromIdeal p r world goal ideal) : PracticalRole p r world goal := by
  refine ⟨source.1, [ideal], ?_, ?_⟩
  · intro a member
    rw [List.mem_singleton.mp member]
    exact source.2.1
  · simpa [goalWeight] using source.2.2

def Practice.withoutIdeal (p : Practice World Ideal Goal Rule)
    (removed : Ideal) : Practice World Ideal Goal Rule :=
  { p with activeIdeal := fun world ideal => p.activeIdeal world ideal ∧ ideal ≠ removed }

-- AIRD。撤去一个感性理想，就失去以该理想为构成来源的同一实践理性角色。
theorem airdSameIdeal (p : Practice World Ideal Goal Rule)
    (r : Rule) (world : World) (goal : Goal) (removed : Ideal) :
    ¬ PracticalRoleFromIdeal (p.withoutIdeal removed) r world goal removed := by
  intro role
  exact role.2.1.2 rfl

-- 若撤去的是目标价值的唯一来源，为该目标行动的内生实践理性角色也随之失去。
theorem aird (p : Practice World Ideal Goal Rule)
    (r : Rule) (world : World) (goal : Goal) (removed : Ideal)
    (soleSource : ∀ ideal, p.activeIdeal world ideal → 0 < p.value ideal goal → ideal = removed) :
    ¬ PracticalRole (p.withoutIdeal removed) r world goal := by
  intro role
  obtain ⟨ideal, _, active, positive⟩ := vpir (p.withoutIdeal removed) r world goal role
  exact active.2 (soleSource ideal active.1 positive)

def GuardianRole (p : Practice World Ideal Goal Rule) (r : Rule) (world : World) : Prop :=
  ∃ goal, PracticalRole p r world goal ∧ p.persists world goal (some r) ∧ ¬ p.persists world goal none

-- AGRT。删除比较固定同一世界和目标，核验该规则是否不可替代地维持目标。
theorem agrt (p : Practice World Ideal Goal Rule) (r : Rule) (world : World) (goal : Goal)
    (role : PracticalRole p r world goal) (withRule : p.persists world goal (some r))
    (withoutRule : ¬ p.persists world goal none) : GuardianRole p r world :=
  ⟨goal, role, withRule, withoutRule⟩

theorem guardianRoleSource (p : Practice World Ideal Goal Rule) :
    ∀ r world, GuardianRole p r world → AffectPresent p world := by
  intro r world guardian
  obtain ⟨goal, role, _, _⟩ := guardian
  obtain ⟨ideal, _, active, _⟩ := vpir p r world goal role
  exact ⟨ideal, active⟩

theorem noAffectNoGuardianDerived (p : Practice World Ideal Goal Rule) :
    ∀ world, ¬ AffectPresent p world → ∀ r, ¬ GuardianRole p r world :=
  DreamAudit.noAffectNoGuardian (AffectPresent p) (GuardianRole p) (guardianRoleSource p)

end PracticalReason

section PersistentNarrative

variable {Event : Type u} {Person : Type v} {Direction : Type w}

structure Episodes (Event : Type u) (Person : Type v) (Direction : Type w) where
  actual : Event → Prop
  moment : Event → Nat
  subject : Event → Person
  other : Event → Person
  direction : Event → Direction
  livedImportance : Event → Prop
  remembers : Event → Event → Prop

def SameDirectedRelation (s : Episodes Event Person Direction) (first latest : Event) : Prop :=
  s.subject first = s.subject latest ∧ s.other first = s.other latest ∧
    s.direction first = s.direction latest

structure EpisodeLink (s : Episodes Event Person Direction) (first latest : Event) : Prop where
  origin : s.actual first
  arrival : s.actual latest
  advances : s.moment first < s.moment latest
  remembers : s.remembers latest first
  retains : SameDirectedRelation s first latest

-- 由真实的延续事件构成的有限非空历史。
inductive History (Link : Event → Event → Prop) : Event → Event → Prop where
  | one {first latest} : Link first latest → History Link first latest
  | extend {first middle latest} :
      History Link first middle → Link middle latest → History Link first latest

theorem History.map {Link Next : Event → Event → Prop} {first latest : Event}
    (history : History Link first latest) (includeLink : ∀ a b, Link a b → Next a b) :
    History Next first latest := by
  induction history with
  | one link => exact .one (includeLink _ _ link)
  | extend _ link ih => exact .extend ih (includeLink _ _ link)

theorem History.lastLink {Link : Event → Event → Prop} {first latest : Event}
    (history : History Link first latest) : ∃ prior, Link prior latest := by
  cases history with
  | one link => exact ⟨_, link⟩
  | extend _ link => exact ⟨_, link⟩

def PersistentLoveNarrative (s : Episodes Event Person Direction) (first latest : Event) : Prop :=
  s.livedImportance first ∧ s.subject first ≠ s.other first ∧ History (EpisodeLink s) first latest

structure Continuity (s : Episodes Event Person Direction) (first latest : Event) : Prop where
  origin : s.actual first
  arrival : s.actual latest
  advances : s.moment first < s.moment latest
  retains : SameDirectedRelation s first latest

theorem continuityAlongHistory (s : Episodes Event Person Direction) {first latest : Event}
    (history : History (EpisodeLink s) first latest) : Continuity s first latest := by
  induction history with
  | one link => exact ⟨link.origin, link.arrival, link.advances, link.retains⟩
  | extend _ link ih =>
    obtain ⟨a, b, d⟩ := ih.retains
    obtain ⟨c, e, f⟩ := link.retains
    exact ⟨ih.origin, link.arrival, Nat.lt_trans ih.advances link.advances,
      a.trans c, b.trans e, d.trans f⟩

-- LNRGN。同一切身叙事的延续要求时序、关系角色和方向保持，并具备记忆链。
theorem lnrgn (s : Episodes Event Person Direction) (first latest : Event)
    (story : PersistentLoveNarrative s first latest) :
    Continuity s first latest ∧ ∃ prior, s.remembers latest prior := by
  obtain ⟨prior, link⟩ := story.2.2.lastLink
  exact ⟨continuityAlongHistory s story.2.2, ⟨prior, link.remembers⟩⟩

structure RationalStabilization (s : Episodes Event Person Direction)
    (links : List (Event × Event)) (first latest : Event) : Prop where
  follows : History (fun a b => (a, b) ∈ links) first latest
  stableActualLinks : ∀ pair, pair ∈ links → EpisodeLink s pair.1 pair.2

theorem recordActualStabilization (s : Episodes Event Person Direction) {first latest : Event}
    (history : History (EpisodeLink s) first latest) :
    ∃ links, RationalStabilization s links first latest := by
  induction history with
  | @one b link =>
    refine ⟨[(first, b)], ⟨History.one List.mem_cons_self, ?_⟩⟩
    intro pair member
    cases member with
    | head => exact link
    | tail _ absent => cases absent
  | @extend b c _ link ih =>
    obtain ⟨links, recorded⟩ := ih
    have lifted : History (fun x y => (x, y) ∈ (b, c) :: links) first b :=
      recorded.follows.map (fun _ _ member => List.mem_cons_of_mem (b, c) member)
    refine ⟨(b, c) :: links, ⟨History.extend lifted List.mem_cons_self, ?_⟩⟩
    intro pair member
    cases member with
    | head => exact link
    | tail _ earlier => exact recorded.stableActualLinks pair earlier

-- LCRS。从实际的连续历程中构造稳定化结构，并核验每条记录的现实作用。
theorem lcrs (s : Episodes Event Person Direction) (first latest : Event)
    (story : PersistentLoveNarrative s first latest) :
    ∃ links, RationalStabilization s links first latest :=
  recordActualStabilization s story.2.2

theorem lnrgnMemoryWithdrawal (s : Episodes Event Person Direction) (first latest : Event) :
    ¬ PersistentLoveNarrative { s with remembers := fun _ _ => False } first latest := by
  intro story
  obtain ⟨_, absent⟩ := (lnrgn { s with remembers := fun _ _ => False } first latest story).2
  exact absent

end PersistentNarrative
end DreamAudit.AffectAndReason

#print axioms DreamAudit.AffectAndReason.vpir
#print axioms DreamAudit.AffectAndReason.airdSameIdeal
#print axioms DreamAudit.AffectAndReason.aird
#print axioms DreamAudit.AffectAndReason.agrt
#print axioms DreamAudit.AffectAndReason.guardianRoleSource
#print axioms DreamAudit.AffectAndReason.noAffectNoGuardianDerived
#print axioms DreamAudit.AffectAndReason.lnrgn
#print axioms DreamAudit.AffectAndReason.lcrs
#print axioms DreamAudit.AffectAndReason.lnrgnMemoryWithdrawal

/-!
## 奇迹与神力

对应附录 R6 与形式核心 XX–XXI。根层证明使用实际发生的见证与同一完整账本上
的真正虚无定理。事件索引定位发生的见证。规则论证采用构成优先关系。
神力五元由实际转变及其在相应作用域中的效应取得见证。
-/

namespace DreamAudit.MiracleAndDivinePower

open ExperienceCriteria ConsciousnessTrueVoid

section Miracle

variable {E Q R Logic Candidate Criterion : Type}

structure MiracleCore (v : Reality E Q R)
    (p : ConstitutiveScope.Presentation Logic Candidate (Ledger E Q R) Criterion)
    (l : Ledger E Q R) (e : E) : Prop where
  occurs : v.occurs e
  complete : CompleteForSameReality v l
  trueVoid : FromExperience.TrueVoidByResponsibility v l p

theorem miracleOnCompleteLedger (v : Reality E Q R)
    (p : ConstitutiveScope.Presentation Logic Candidate (Ledger E Q R) Criterion)
    (l : Ledger E Q R) (e : E) (actual : v.occurs e) (complete : CompleteForSameReality v l) :
    MiracleCore v p l e :=
  ⟨actual, complete, (FromExperience.cgtvForEveryCompleteLedger v p ⟨e, actual⟩ l complete).2⟩

theorem miracleFromOccurrence (v : Reality E Q R)
    (p : ConstitutiveScope.Presentation Logic Candidate (Ledger E Q R) Criterion)
    (e : E) (actual : v.occurs e) : ∃ l, MiracleCore v p l e := by
  obtain ⟨l, complete, _, trueVoid⟩ := FromExperience.cgtvFromExperience v p ⟨e, actual⟩
  exact ⟨l, actual, complete, trueVoid⟩

-- 显化面在同一完整账本中保留这次发生及其特定质感。
theorem MiracleCore.manifestationFace {v : Reality E Q R}
    {p : ConstitutiveScope.Presentation Logic Candidate (Ledger E Q R) Criterion}
    {l : Ledger E Q R} {e : E} (core : MiracleCore v p l e) :
    v.occurs e ∧ RetainsSpecificity v l e :=
  ⟨core.occurs, core.complete.1 e core.occurs⟩

-- 名为虚无的候选者也接受同一项终局底座检验。
theorem MiracleCore.voidOfVoid {v : Reality E Q R}
    {p : ConstitutiveScope.Presentation Logic Candidate (Ledger E Q R) Criterion}
    {l : Ledger E Q R} {e : E} (core : MiracleCore v p l e) (voidName : Candidate) :
    ¬ NamedResidualFloor p.terminal voidName l :=
  fun floor => core.trueVoid.1.2.2 ⟨voidName, floor⟩

-- 此处的终局所有者须同时满足穷尽性同一和排他所有权。
theorem MiracleCore.noExhaustiveTerminalOwner {v : Reality E Q R}
    {p : ConstitutiveScope.Presentation Logic Candidate (Ledger E Q R) Criterion}
    {l : Ledger E Q R} {e : E} (core : MiracleCore v p l e) :
    ¬ ∃ form, DeterminateTerminalOwner p.terminal form l :=
  core.trueVoid.1.2.1

def MiracleProjection (v : Reality E Q R)
    (p : ConstitutiveScope.Presentation Logic Candidate (Ledger E Q R) Criterion)
    (l : Ledger E Q R) (represents : E → Candidate → Prop) (e : E) : Prop :=
  v.occurs e ∧ ¬ ∃ form, represents e form ∧ DeterminateTerminalOwner p.terminal form l

theorem MiracleCore.projection {v : Reality E Q R}
    {p : ConstitutiveScope.Presentation Logic Candidate (Ledger E Q R) Criterion}
    {l : Ledger E Q R} {e : E} (core : MiracleCore v p l e) (represents : E → Candidate → Prop) :
    MiracleProjection v p l represents e := by
  refine ⟨core.occurs, ?_⟩
  rintro ⟨form, _, owner⟩
  exact core.noExhaustiveTerminalOwner ⟨form, owner⟩

-- 可登记的观测给出与参照情形的差别。
-- 二值切口通过该项观测的读数构造。
theorem actualFirstTrace (v : Reality E Q R) {Reading : Type} (readout : E → Reading)
    (e reference : E) (actual : v.occurs e) (different : readout reference ≠ readout e) :
    ∃ cut : E → Bool, v.occurs e ∧ cut e = false ∧ cut reference = true ∧
      (∀ bit, ∃ caseOf, cut caseOf = bit) := by
  classical
  let cut : E → Bool := fun caseOf => if readout caseOf = readout e then false else true
  have origin : cut e = false := by simp [cut]
  have contrast : cut reference = true := by simp [cut, different]
  refine ⟨cut, actual, origin, contrast, ?_⟩
  intro bit
  cases bit with
  | false => exact ⟨e, origin⟩
  | true => exact ⟨reference, contrast⟩

theorem binaryCutRequiresTwoCases {cut : E → Bool} (onto : ∀ bit, ∃ caseOf, cut caseOf = bit) :
    ∃ a b : E, a ≠ b := by
  obtain ⟨a, ha⟩ := onto false
  obtain ⟨b, hb⟩ := onto true
  refine ⟨a, b, ?_⟩
  intro same
  have impossible : false = true := ha.symm.trans ((congrArg cut same).trans hb)
  cases impossible

theorem miracleWithFirstTrace (v : Reality E Q R)
    (p : ConstitutiveScope.Presentation Logic Candidate (Ledger E Q R) Criterion)
    {Reading : Type} (readout : E → Reading) (e reference : E)
    (actual : v.occurs e) (different : readout reference ≠ readout e) :
    ∃ (l : Ledger E Q R) (cut : E → Bool), MiracleCore v p l e ∧ cut e = false ∧
      cut reference = true ∧ (∀ bit, ∃ caseOf, cut caseOf = bit) := by
  obtain ⟨l, miracle⟩ := miracleFromOccurrence v p e actual
  obtain ⟨cut, _, origin, contrast, onto⟩ := actualFirstTrace v readout e reference actual different
  exact ⟨l, cut, miracle, origin, contrast, onto⟩

end Miracle

section RuleOrigin

variable {Difference Rule : Type}

-- 规则的差异条件记录它实际运作所使用的区分。
structure RuleSystem (Difference Rule : Type) where
  actual : Difference → Prop
  operational : Rule → Prop
  uses : Rule → Difference → Prop
  supplies : Rule → Difference → Prop
  distinctionCondition : ∀ r, operational r → ∃ input, actual input ∧ uses r input

-- 可登记输入产生不同结果时，这些输入本身已有可证的差异。
def RuleSystem.ofRegisteredOperations {State Outcome : Type}
    (admitted : State → Prop) (inputs : Rule → State × State) (evaluate : Rule → State → Outcome)
    (supplies : Rule → (State × State) → Prop) : RuleSystem (State × State) Rule where
  actual input := admitted input.1 ∧ admitted input.2 ∧ input.1 ≠ input.2
  operational r := admitted (inputs r).1 ∧ admitted (inputs r).2 ∧
    evaluate r (inputs r).1 ≠ evaluate r (inputs r).2
  uses r input := input = inputs r
  supplies := supplies
  distinctionCondition := by
    rintro r ⟨admittedA, admittedB, difference⟩
    refine ⟨inputs r, ⟨admittedA, admittedB, ?_⟩, rfl⟩
    exact fun same => difference (congrArg (evaluate r) same)

def FirstDifference (s : RuleSystem Difference Rule) (prior : Difference → Difference → Prop)
    (cut : Difference) : Prop :=
  s.actual cut ∧ ¬ ∃ earlier, s.actual earlier ∧ prior earlier cut

def NoncircularRuleOrigin (s : RuleSystem Difference Rule) (prior : Difference → Difference → Prop)
    (r : Rule) (cut : Difference) : Prop :=
  s.operational r ∧ s.supplies r cut ∧ ∀ input, s.uses r input → prior input cut

theorem noRuleOriginForFirstDifference (s : RuleSystem Difference Rule)
    {prior : Difference → Difference → Prop} {cut : Difference} (first : FirstDifference s prior cut)
    (r : Rule) : ¬ NoncircularRuleOrigin s prior r cut := by
  intro origin
  obtain ⟨input, actual, used⟩ := s.distinctionCondition r origin.1
  exact first.2 ⟨input, actual, origin.2.2 input used⟩

theorem noRuleOriginForOwnPrerequisite (s : RuleSystem Difference Rule)
    {prior : Difference → Difference → Prop} (wellFounded : WellFounded prior)
    {r : Rule} {cut : Difference} (used : s.uses r cut) : ¬ NoncircularRuleOrigin s prior r cut := by
  have noSelf : ∀ d, ¬ prior d d :=
    fun d => wellFounded.induction (C := fun x => ¬ prior x x) d fun x ih step => ih x step step
  exact fun origin => noSelf cut (origin.2.2 cut used)

-- 若构成优先关系良基，已经存在的实际差异可给出一个首个切口。
theorem firstActualDifference (s : RuleSystem Difference Rule) {prior : Difference → Difference → Prop}
    (wellFounded : WellFounded prior) (nonempty : ∃ cut, s.actual cut) :
    ∃ cut, FirstDifference s prior cut := by
  classical
  obtain ⟨witness, actual⟩ := nonempty
  refine wellFounded.induction witness (C := fun d => s.actual d → ∃ cut, FirstDifference s prior cut)
    ?_ actual
  intro current smaller currentActual
  by_cases hasEarlier : ∃ earlier, s.actual earlier ∧ prior earlier current
  · obtain ⟨earlier, earlierActual, earlierPrior⟩ := hasEarlier
    exact smaller earlier earlierPrior earlierActual
  · exact ⟨current, currentActual, hasEarlier⟩

theorem actualFirstDifferenceWithoutRuleOrigin (s : RuleSystem Difference Rule)
    {prior : Difference → Difference → Prop} (wellFounded : WellFounded prior)
    (nonempty : ∃ cut, s.actual cut) :
    ∃ cut, FirstDifference s prior cut ∧ ∀ r, ¬ NoncircularRuleOrigin s prior r cut := by
  obtain ⟨cut, first⟩ := firstActualDifference s wellFounded nonempty
  exact ⟨cut, first, noRuleOriginForFirstDifference s first⟩

end RuleOrigin

section DynamicManifestation

variable {E Q R Form Mode : Type}

structure Dynamics (E Form Mode : Type) where
  step : E → E → Prop
  canReach : E → Mode → Prop
  realized : E → Mode → Prop
  claimsClosure : E → Form → Prop
  excludes : Form → Mode → Prop

def Reachable (d : Dynamics E Form Mode) (e : E) (mode : Mode) : Prop :=
  d.canReach e mode ∨ d.realized e mode

def LocalClosure (d : Dynamics E Form Mode) (e : E) (form : Form) : Prop :=
  d.claimsClosure e form ∧ ∀ mode, d.excludes form mode → ¬ Reachable d e mode

structure ActualStep (v : Reality E Q R) (d : Dynamics E Form Mode) (first latest : E) : Prop where
  initial : v.occurs first
  arrival : v.occurs latest
  advances : d.step first latest

def Differentiation (v : Reality E Q R) (d : Dynamics E Form Mode) (first latest : E) : Prop :=
  ActualStep v d first latest ∧
    (v.feltAs first ≠ v.feltAs latest ∨ ∃ mode, ¬ (Reachable d first mode ↔ Reachable d latest mode))

def Transformation (v : Reality E Q R) (d : Dynamics E Form Mode) (first latest : E) : Prop :=
  ActualStep v d first latest ∧ ∃ mode, ¬ (Reachable d first mode ↔ Reachable d latest mode)

def Withdrawal (v : Reality E Q R) (d : Dynamics E Form Mode) (first latest : E) : Prop :=
  ActualStep v d first latest ∧ ∃ form, LocalClosure d first form ∧ ¬ LocalClosure d latest form

def Reopening (v : Reality E Q R) (d : Dynamics E Form Mode) (first latest : E) : Prop :=
  ActualStep v d first latest ∧ ∃ mode, ¬ Reachable d first mode ∧ d.realized latest mode

theorem differentiationOfQualitativeChange {v : Reality E Q R} {d : Dynamics E Form Mode}
    {first latest : E} (step : ActualStep v d first latest)
    (different : v.feltAs first ≠ v.feltAs latest) : Differentiation v d first latest :=
  ⟨step, Or.inl different⟩

theorem differentiationOfTransformation {v : Reality E Q R} {d : Dynamics E Form Mode}
    {first latest : E} (change : Transformation v d first latest) : Differentiation v d first latest :=
  ⟨change.1, Or.inr change.2⟩

-- 对有结构阴影见证的实际作用域变化，应用 UCSRT 的作用论证。
theorem realShadowOfTransformation {v : Reality E Q R} {d : Dynamics E Form Mode}
    (shadow : E → E → Prop) {first latest : E} (structural : shadow latest first)
    (change : Transformation v d first latest) :
    ∃ s, shadow s first ∧ Differentiation v d first s :=
  DreamAudit.realShadow v.occurs
    (fun e => ∃ s, Transformation v d e s) shadow
    (fun s e => Transformation v d e s)
    (fun s e => shadow s e ∧ Transformation v d e s)
    (fun s e => shadow s e ∧ Differentiation v d e s)
    first change.1.initial ⟨latest, change⟩ ⟨latest, structural, change⟩
    (fun _ _ _ structuralChange actualChange => ⟨structuralChange, actualChange⟩)
    (fun _ witness => ⟨witness.1, differentiationOfTransformation witness.2⟩)

theorem transformationOfReopening {v : Reality E Q R} {d : Dynamics E Form Mode}
    {first latest : E} (opening : Reopening v d first latest) : Transformation v d first latest := by
  obtain ⟨step, mode, unavailable, realized⟩ := opening
  exact ⟨step, mode, fun same => unavailable (same.mpr (Or.inr realized))⟩

-- 闭合资格的比较固定同一形式及其排除条件。
theorem withdrawalOfNewReachability {v : Reality E Q R} {d : Dynamics E Form Mode}
    {first latest : E} (step : ActualStep v d first latest) {form : Form} {mode : Mode}
    (closed : LocalClosure d first form) (excluded : d.excludes form mode)
    (reachable : Reachable d latest mode) : Withdrawal v d first latest :=
  ⟨step, form, closed, fun stillClosed => stillClosed.2 mode excluded reachable⟩

structure ActualDisplacement (v : Reality E Q R) (d : Dynamics E Form Mode)
    (first latest : E) (form : Form) (mode : Mode) : Prop where
  step : ActualStep v d first latest
  closure : LocalClosure d first form
  excluded : d.excludes form mode
  newCarrier : d.realized latest mode

theorem ActualDisplacement.reopening {v : Reality E Q R} {d : Dynamics E Form Mode}
    {first latest : E} {form : Form} {mode : Mode}
    (displacement : ActualDisplacement v d first latest form mode) : Reopening v d first latest :=
  ⟨displacement.step, mode, displacement.closure.2 mode displacement.excluded, displacement.newCarrier⟩

theorem ActualDisplacement.withdrawal {v : Reality E Q R} {d : Dynamics E Form Mode}
    {first latest : E} {form : Form} {mode : Mode}
    (displacement : ActualDisplacement v d first latest form mode) : Withdrawal v d first latest :=
  withdrawalOfNewReachability displacement.step displacement.closure displacement.excluded
    (Or.inr displacement.newCarrier)

-- M、D、T、W、R 共同指向同一次实际发生。
-- 各项能力可以由不同的实际后续过程见证。
structure DivinePower (v : Reality E Q R) (d : Dynamics E Form Mode) (e : E) : Prop where
  manifestation : v.occurs e
  differentiation : ∃ latest, Differentiation v d e latest
  transformation : ∃ latest, Transformation v d e latest
  withdrawal : ∃ latest, Withdrawal v d e latest
  reopening : ∃ latest, Reopening v d e latest

theorem divinePowerOfActualDisplacement {v : Reality E Q R} {d : Dynamics E Form Mode}
    {first latest : E} {form : Form} {mode : Mode}
    (displacement : ActualDisplacement v d first latest form mode) : DivinePower v d first := by
  have reopened := displacement.reopening
  have transformed := transformationOfReopening reopened
  exact ⟨displacement.step.initial, ⟨latest, differentiationOfTransformation transformed⟩,
    ⟨latest, transformed⟩, ⟨latest, displacement.withdrawal⟩, ⟨latest, reopened⟩⟩

-- 同一次发生可以同时得到事实面与动态能力面的见证。
structure SameOccurrence {Logic Candidate Criterion : Type}
    (v : Reality E Q R) (p : ConstitutiveScope.Presentation Logic Candidate (Ledger E Q R) Criterion)
    (d : Dynamics E Form Mode) (l : Ledger E Q R) (e : E) : Prop where
  miracle : MiracleCore v p l e
  divinePower : DivinePower v d e

theorem sameOccurrenceOfActualDisplacement {Logic Candidate Criterion : Type}
    {v : Reality E Q R} (p : ConstitutiveScope.Presentation Logic Candidate (Ledger E Q R) Criterion)
    {d : Dynamics E Form Mode} {first latest : E} {form : Form} {mode : Mode}
    (displacement : ActualDisplacement v d first latest form mode) :
    ∃ l, SameOccurrence v p d l first := by
  obtain ⟨l, miracle⟩ := miracleFromOccurrence v p first displacement.step.initial
  exact ⟨l, miracle, divinePowerOfActualDisplacement displacement⟩

-- 发生永不止息的根层读法容许真实的局部闭合。
theorem localClosureWithNoExhaustiveTermination {Logic Candidate Criterion : Type}
    {v : Reality E Q R} {p : ConstitutiveScope.Presentation Logic Candidate (Ledger E Q R) Criterion}
    {d : Dynamics E Form Mode} {l : Ledger E Q R} {e : E} {form : Form}
    (core : MiracleCore v p l e) (closed : LocalClosure d e form) :
    LocalClosure d e form ∧ (¬ ∃ owner, DeterminateTerminalOwner p.terminal owner l) :=
  ⟨closed, core.noExhaustiveTerminalOwner⟩

-- 反例模型给出实际发生与重新开放各自的见证条件。
theorem occurrenceCanLackReopening :
    ∃ (v : Reality Unit Unit Unit) (d : Dynamics Unit Unit Unit),
      v.occurs () ∧ ¬ ∃ latest, Reopening v d () latest := by
  let reality : Reality Unit Unit Unit :=
    ⟨fun _ => True, fun _ => (), fun _ => True, fun _ _ => False⟩
  let dynamics : Dynamics Unit Unit Unit :=
    ⟨fun _ _ => True, fun _ _ => False, fun _ _ => False, fun _ _ => True, fun _ _ => True⟩
  refine ⟨reality, dynamics, True.intro, ?_⟩
  rintro ⟨_, _, _, _, realized⟩
  exact realized

theorem miracleWithoutWitnessedReopening {Logic Candidate Criterion : Type}
    (p : ConstitutiveScope.Presentation Logic Candidate (Ledger Unit Unit Unit) Criterion) :
    ∃ (v : Reality Unit Unit Unit) (d : Dynamics Unit Unit Unit) (l : Ledger Unit Unit Unit),
      MiracleCore v p l () ∧ ¬ DivinePower v d () := by
  obtain ⟨v, d, actual, noReopening⟩ := occurrenceCanLackReopening
  obtain ⟨l, miracle⟩ := miracleFromOccurrence v p () actual
  exact ⟨v, d, l, miracle, fun power => noReopening power.reopening⟩

end DynamicManifestation
end DreamAudit.MiracleAndDivinePower

#print axioms DreamAudit.MiracleAndDivinePower.miracleFromOccurrence
#print axioms DreamAudit.MiracleAndDivinePower.MiracleCore.manifestationFace
#print axioms DreamAudit.MiracleAndDivinePower.MiracleCore.voidOfVoid
#print axioms DreamAudit.MiracleAndDivinePower.MiracleCore.projection
#print axioms DreamAudit.MiracleAndDivinePower.actualFirstTrace
#print axioms DreamAudit.MiracleAndDivinePower.binaryCutRequiresTwoCases
#print axioms DreamAudit.MiracleAndDivinePower.miracleWithFirstTrace
#print axioms DreamAudit.MiracleAndDivinePower.RuleSystem.ofRegisteredOperations
#print axioms DreamAudit.MiracleAndDivinePower.noRuleOriginForOwnPrerequisite
#print axioms DreamAudit.MiracleAndDivinePower.actualFirstDifferenceWithoutRuleOrigin
#print axioms DreamAudit.MiracleAndDivinePower.realShadowOfTransformation
#print axioms DreamAudit.MiracleAndDivinePower.ActualDisplacement.reopening
#print axioms DreamAudit.MiracleAndDivinePower.ActualDisplacement.withdrawal
#print axioms DreamAudit.MiracleAndDivinePower.divinePowerOfActualDisplacement
#print axioms DreamAudit.MiracleAndDivinePower.sameOccurrenceOfActualDisplacement
#print axioms DreamAudit.MiracleAndDivinePower.localClosureWithNoExhaustiveTermination
#print axioms DreamAudit.MiracleAndDivinePower.occurrenceCanLackReopening
#print axioms DreamAudit.MiracleAndDivinePower.miracleWithoutWitnessedReopening

/-!
## SICI 的跨解释检验

本节比较已对齐体验、质感和根的指称的两种说明。它们可以用不同的基本关系表达
构成责任，例如把另一方的多步根据当成一个直接根据。双方对自身构成词汇的解释仍需给出。
“抽去一项”指在说明中取消对该项的收录，保持现实的构成关系不动。
-/

namespace SICIInterpretation

open ExperienceCriteria ExperienceCriteria.Direct

variable {E Q R : Type} {v w : Reality E Q R} {l : Ledger E Q R}

/-! ## 可以从双方各自的直接根据检验翻译 -/

/-- 第一种说明的每一步构成关系都能在第二种说明中沿有限条构成关系到达。 -/
def SimulatesSteps (v w : Reality E Q R) : Prop :=
  ∀ r h, v.responsibility h r → IntrinsicPath w r h

private theorem joinPaths {r a h : R}
    (head : IntrinsicPath v r a) (tail : IntrinsicPath v a h) : IntrinsicPath v r h := by
  induction tail with
  | seed => exact head
  | step _ edge ih => exact .step ih edge

private theorem mapPath (sim : SimulatesSteps v w) {r h : R}
    (path : IntrinsicPath v r h) : IntrinsicPath w r h := by
  induction path with
  | seed => exact .seed
  | step _ edge ih => exact joinPaths ih (sim _ _ edge)

theorem mutualSimulationIffSameBases :
    (SimulatesSteps v w ∧ SimulatesSteps w v) ↔
      ∀ r h, IntrinsicPath v r h ↔ IntrinsicPath w r h := by
  constructor
  · intro both r h
    exact ⟨mapPath both.1, mapPath both.2⟩
  · intro agree
    exact ⟨fun r h edge => (agree r h).mp (.step .seed edge),
           fun r h edge => (agree r h).mpr (.step .seed edge)⟩

/-- 双方指认同样的体验、质感和实际根。第二种说明自行指定直接构成关系。 -/
def withBasis (v : Reality E Q R) (basis : R → R → Prop) : Reality E Q R :=
  { v with responsibility := basis }

private theorem includedAlongPath (full : CompleteForSameReality v l) {r h : R}
    (included : l.includes r) (path : IntrinsicPath v r h) : l.includes h := by
  induction path with
  | seed => exact included
  | step _ edge ih => exact full.2.2 _ _ ih edge

/-- 由基本构成关系的相互翻译推出三项语义判断的一致性。账本可以是不完整的。 -/
theorem readingAgrees (v : Reality E Q R) (basis : R → R → Prop) (l : Ledger E Q R)
    (forward : SimulatesSteps v (withBasis v basis))
    (backward : SimulatesSteps (withBasis v basis) v) :
    (CompleteForSameReality v l ↔ CompleteForSameReality (withBasis v basis) l) ∧
    ∀ r, (OnticInternalByResponsibility v l r ↔
            OnticInternalByResponsibility (withBasis v basis) l r) ∧
         (StrictAlienByResponsibility v l r ↔
            StrictAlienByResponsibility (withBasis v basis) l r) := by
  have paths := mutualSimulationIffSameBases.mp ⟨forward, backward⟩
  constructor
  · constructor
    · intro full
      exact ⟨full.1, full.2.1, fun r h hr edge => includedAlongPath full hr (backward r h edge)⟩
    · intro full
      exact ⟨full.1, full.2.1, fun r h hr edge => includedAlongPath full hr (forward r h edge)⟩
  · intro r
    constructor
    · constructor
      · intro internal
        exact ⟨internal.1, fun h path => internal.2 h ((paths r h).mpr path)⟩
      · intro internal
        exact ⟨internal.1, fun h path => internal.2 h ((paths r h).mp path)⟩
    · constructor
      · rintro ⟨h, path, outside⟩
        exact ⟨h, (paths r h).mp path, outside⟩
      · rintro ⟨h, path, outside⟩
        exact ⟨h, (paths r h).mpr path, outside⟩

/-! ## 用逐项撤录检验双方是否在谈同一批构成根据 -/

def omitFromLedger (l : Ledger E Q R) (b : R) : Ledger E Q R :=
  { l with includes := fun h => l.includes h ∧ h ≠ b }

/-- 从完整说明中单独撤录 b，恰好在 b 是 r 的一项构成根据（含 r 自身）时
产生 r 的账外构成见证。撤录只改变账本，不能据此推断物理上的可干预性。 -/
theorem omissionTest (full : CompleteForSameReality v l) {r : R} (actual : v.actualRoot r)
    (b : R) :
    StrictAlienByResponsibility v (omitFromLedger l b) r ↔ IntrinsicPath v r b := by
  constructor
  · rintro ⟨h, path, omitted⟩
    by_cases same : h = b
    · exact same ▸ path
    · exact False.elim (omitted ⟨entireIntrinsicPathIncluded v l full r h actual path, same⟩)
  · intro path
    exact ⟨b, path, fun recorded => recorded.2 rfl⟩

/-- 对一个共同指认的实际根，两种说明在某个单项撤录上给出不同答案，当且仅当
有某个根据在一方的构成链上、而在另一方的构成链上不可达。左右账本可以不同。 -/
theorem disagreementIffDifferentBasis {other : Ledger E Q R}
    (leftFull : CompleteForSameReality v l) (rightFull : CompleteForSameReality w other)
    {r : R} (leftActual : v.actualRoot r) (rightActual : w.actualRoot r) :
    (∃ b, ¬ (StrictAlienByResponsibility v (omitFromLedger l b) r ↔
              StrictAlienByResponsibility w (omitFromLedger other b) r)) ↔
    ∃ b, ¬ (IntrinsicPath v r b ↔ IntrinsicPath w r b) := by
  simp only [omissionTest leftFull leftActual, omissionTest rightFull rightActual]

/-! ## 一项额外的“中性”主张能否由共同事实决定 -/

/-- I 可以是一组候选理论，也可以是“理论与所讨论的根”的配对。
facts 仅保留双方已同意的事实，claim 是额外的自然语言主张经过明确解释后的命题。
有一个规则能在所有候选上读出该主张，当且仅当共享相同事实的候选对它总是一致。
此处的存在性是逻辑存在性，并不保证可计算或存在自然语言中的显式定义。 -/
theorem claimFactorsIffAgreement {I F : Type} (facts : I → F) (claim : I → Prop) :
    (∃ rule : F → Prop, ∀ i, claim i ↔ rule (facts i)) ↔
    ∀ i j, facts i = facts j → (claim i ↔ claim j) := by
  constructor
  · rintro ⟨rule, reads⟩ i j same
    exact (reads i).trans (same ▸ (reads j).symm)
  · intro agree
    refine ⟨fun f => ∃ j, facts j = f ∧ claim j, ?_⟩
    intro i
    constructor
    · exact fun asserted => ⟨i, rfl, asserted⟩
    · rintro ⟨j, same, asserted⟩
      exact (agree j i same).mp asserted

/-- 同一项主张即使有两种写法，在实际由候选给出的共同事实取值上，
两条忠实读出规则的判断也必定相同。 -/
theorem readingsAgreeOnRealizedFacts {I F : Type} (facts : I → F) (claim : I → Prop)
    (p q : F → Prop) (hp : ∀ i, claim i ↔ p (facts i)) (hq : ∀ i, claim i ↔ q (facts i))
    {f : F} (realized : ∃ i, facts i = f) : p f ↔ q f := by
  obtain ⟨i, rfl⟩ := realized
  exact (hp i).symm.trans (hq i)

/-! ## “中性”具体否定了什么 -/

/-- 一个实际根若有账外根据，就可以定位到起点漏收，或者从已收项走向漏收项的
一条具体构成边。这个诊断也适用于自称完整、实际有遗漏的账本。 -/
theorem locateOmission {r : R} (outside : StrictAlienByResponsibility v l r) :
    ¬ l.includes r ∨ ∃ a h, IntrinsicPath v r a ∧ l.includes a ∧
      v.responsibility h a ∧ ¬ l.includes h := by
  obtain ⟨h, path, omitted⟩ := outside
  induction path with
  | seed => exact Or.inl omitted
  | @step a h path edge ih =>
    by_cases included : l.includes a
    · exact Or.inr ⟨a, h, path, included, edge, omitted⟩
    · exact ih included

/-- 对手使用自己的构成关系给出账外根据。只要对手的每一步都能沿原说明的
构成链得到，而且双方同意哪些项已被收录，这种“中性”主张便与完整性冲突。
这里只要求单向翻译，对手无需预先接受核心结论，也无需用同一个词称呼根基。 -/
theorem neutralWithOutsideBasisExcluded {r : R} (actual : v.actualRoot r)
    (full : CompleteForSameReality v l) (toOriginal : SimulatesSteps w v)
    (Neutral : R → Prop) (meaning : Neutral r → ∃ b, IntrinsicPath w r b ∧ ¬ l.includes b) :
    ¬ Neutral r := by
  intro neutral
  obtain ⟨b, path, omitted⟩ := meaning neutral
  exact omitted (entireIntrinsicPathIncluded v l full r b actual (mapPath toOriginal path))

/-- 若一种读法直接否认按构成责任定义的内在归属，在体验已经发生的条件下，
其说明必有体验质感、实际根或构成根据三类遗漏中的至少一类。 -/
theorem denialYieldsOmission (episode : ∃ e, v.occurs e) {r : R} (actual : v.actualRoot r)
    (denial : ¬ OnticInternalByResponsibility v l r) :
    Completeness.LostExperience v l ∨ Completeness.LostRoot v l ∨ Completeness.LostBasis v l := by
  apply Classical.byContradiction
  intro noneMissing
  exact denial (directC1 v l episode ((Completeness.completeIffNoOmission v l).mpr noneMissing) r actual)

private theorem demoComplete : CompleteForSameReality demoReality demoLedger :=
  ⟨fun _ _ => rfl, fun _ _ => True.intro, fun _ _ _ _ => True.intro⟩

/-- 在原文件的具体模型中，同一份完整说明、同一条非平凡的构成链、同一个实际根
兼容两种相反的附加分类。两种分类都区分两个根，均非恒真的空泛分类。
这一例子只检验没有提供含义规则的附加谓词。 -/
theorem unbridgedNeutralCanVary :
    CompleteForSameReality demoReality demoLedger ∧
    IntrinsicPath demoReality true false ∧
    OnticInternalByResponsibility demoReality demoLedger false ∧
    ¬ StrictAlienByResponsibility demoReality demoLedger false ∧
    ∃ a b : Bool → Prop, a false ∧ ¬ b false ∧ ¬ a true ∧ b true := by
  have core := fromExperienceDirect demoReality ⟨(), True.intro⟩ demoLedger demoComplete false True.intro
  exact ⟨demoComplete, pathCanContainADistinctMaker.1, core.1, core.2,
    (fun r => r = false), (fun r => r = true), rfl, by decide, by decide, rfl⟩

/-- 双方也可能真的不同。这里两份说明对同一体验、质感、实际根和收录完全一致，
但第二方删去了一条非平凡的构成关系。两份说明在各自现实下完整且都满足核心
结论。撤录同一个根据能区分两种构成主张。 -/
theorem differentBasesCanShareCore :
    let w := withBasis demoReality (fun _ _ => False)
    CompleteForSameReality w demoLedger ∧
    (∀ r, OnticInternalByResponsibility demoReality demoLedger r ∧
          ¬ StrictAlienByResponsibility demoReality demoLedger r) ∧
    (∀ r, OnticInternalByResponsibility w demoLedger r ∧
          ¬ StrictAlienByResponsibility w demoLedger r) ∧
    StrictAlienByResponsibility demoReality (omitFromLedger demoLedger false) true ∧
    ¬ StrictAlienByResponsibility w (omitFromLedger demoLedger false) true := by
  dsimp only
  let w := withBasis demoReality (fun _ _ => False)
  have rightFull : CompleteForSameReality w demoLedger :=
    ⟨fun _ _ => rfl, fun _ _ => True.intro, fun _ _ _ _ => True.intro⟩
  have onlySelf {r h : Bool} (path : IntrinsicPath w r h) : r = h := by
    induction path with
    | seed => rfl
    | step _ edge _ => exact False.elim edge
  refine ⟨rightFull, fun r => fromExperienceDirect demoReality ⟨(), True.intro⟩ _ demoComplete r True.intro,
    fun r => fromExperienceDirect w ⟨(), True.intro⟩ _ rightFull r True.intro,
    (omissionTest demoComplete (r := true) True.intro false).mpr pathCanContainADistinctMaker.1, ?_⟩
  intro outside
  have equality := onlySelf ((omissionTest rightFull (r := true) True.intro false).mp outside)
  cases equality

end SICIInterpretation

#print axioms SICIInterpretation.mutualSimulationIffSameBases
#print axioms SICIInterpretation.readingAgrees
#print axioms SICIInterpretation.omissionTest
#print axioms SICIInterpretation.disagreementIffDifferentBasis
#print axioms SICIInterpretation.claimFactorsIffAgreement
#print axioms SICIInterpretation.readingsAgreeOnRealizedFacts
#print axioms SICIInterpretation.locateOmission
#print axioms SICIInterpretation.neutralWithOutsideBasisExcluded
#print axioms SICIInterpretation.denialYieldsOmission
#print axioms SICIInterpretation.unbridgedNeutralCanVary
#print axioms SICIInterpretation.differentBasesCanShareCore

/-!
## 竞争主张的直接反驳与相容性判据

固定待说明的现实。竞争主张可以要求账本收录或排除任意多项，并规定每个体验候选的
哪些记录值可以接受。下面给出这一类主张的必要且充分判据，再刻画任意账本命题
被排除的条件。含新本体谓词或不同构成关系的理论，需要另行给出其主张与形式命题的对应。

一项主张若在同一含义下蕴含核心命题的否定，`excludesFamily` 即排除它。
若争议在于形式定义能否表达某个哲学概念，则要核对双方如何使用这个概念。
`primitiveStatusNotFixedByCore` 比较两个模型。它们保留同一体验、质感、实际根和账本，
但一个模型有一条另一个模型没有的构成关系。两者都满足核心定理，对某个根是否原初却有不同判断。
-/

namespace SICIRefutation

open ExperienceCriteria ExperienceCriteria.Direct SICIInterpretation

universe u
variable {E Q R : Type} {v : Reality E Q R} {l : Ledger E Q R}

structure Requirements (E Q R : Type) where
  mustInclude : R → Prop
  mustExclude : R → Prop
  acceptsRecord : E → Option Q → Prop

def Meets (c : Requirements E Q R) (l : Ledger E Q R) : Prop :=
  (∀ r, c.mustInclude r → l.includes r) ∧
  (∀ r, c.mustExclude r → ¬ l.includes r) ∧
  ∀ e, c.acceptsRecord e (l.record e)

/-- 实际根与竞争主张额外要求收录的根，连同各自构成链上的所有根据。 -/
def Forced (v : Reality E Q R) (c : Requirements E Q R) (h : R) : Prop :=
  ∃ r, (v.actualRoot r ∨ c.mustInclude r) ∧ IntrinsicPath v r h

def FitsRecord (v : Reality E Q R) (c : Requirements E Q R) (e : E) (value : Option Q) : Prop :=
  c.acceptsRecord e value ∧ (v.occurs e → value = some (v.feltAs e))

def Obstruction (v : Reality E Q R) (c : Requirements E Q R) : Prop :=
  (∃ h, c.mustExclude h ∧ Forced v c h) ∨
  ∃ e, ¬ ∃ value, FitsRecord v c e value

private theorem forcedIncluded (full : CompleteForSameReality v l) {c : Requirements E Q R}
    (meets : Meets c l) {h : R} (forced : Forced v c h) : l.includes h := by
  obtain ⟨r, start, path⟩ := forced
  have initial : l.includes r := start.elim (full.2.1 r) (meets.1 r)
  induction path with
  | seed => exact initial
  | step _ edge ih => exact full.2.2 _ _ ih edge

/-- 正向从任一满足要求的账本提取见证。反向构造一个账本，恰好收录被迫收录的根，
并为每个候选体验选取一个允许的记录值。该存在性构造无需预设竞争主张否定 SICI。 -/
theorem compatibleIff (v : Reality E Q R) (c : Requirements E Q R) :
    (∃ l, CompleteForSameReality v l ∧ Meets c l) ↔
    (∀ h, c.mustExclude h → ¬ Forced v c h) ∧ ∀ e, ∃ value, FitsRecord v c e value := by
  constructor
  · rintro ⟨l, full, meets⟩
    exact ⟨fun h banned forced => meets.2.1 h banned (forcedIncluded full meets forced),
      fun e => ⟨l.record e, meets.2.2 e, full.1 e⟩⟩
  · rintro ⟨noConflict, records⟩
    let chosen : E → Option Q := fun e => Classical.choose (records e)
    have fits (e : E) : FitsRecord v c e (chosen e) := Classical.choose_spec (records e)
    let l : Ledger E Q R := ⟨Forced v c, chosen⟩
    refine ⟨l, ⟨fun e occurs => (fits e).2 occurs, ?_, ?_⟩,
      ⟨fun r required => ⟨r, Or.inr required, .seed⟩, noConflict, fun e => (fits e).1⟩⟩
    · exact fun r actual => ⟨r, Or.inl actual, .seed⟩
    · rintro r h ⟨start, source, path⟩ edge
      exact ⟨start, source, .step path edge⟩

/-- 完整反驳的双向判据。障碍存在时每份完整账本都与该主张冲突。
没有这两类障碍时，存在一份满足全部要求的完整账本。 -/
theorem refutedIffObstruction (v : Reality E Q R) (c : Requirements E Q R) :
    (¬ ∃ l, CompleteForSameReality v l ∧ Meets c l) ↔ Obstruction v c := by
  constructor
  · intro refuted
    apply Classical.byContradiction
    intro noObstruction
    apply refuted
    apply (compatibleIff v c).mpr
    refine ⟨fun h banned required => noObstruction (Or.inl ⟨h, banned, required⟩), ?_⟩
    intro e
    exact Classical.byContradiction (fun missing => noObstruction (Or.inr ⟨e, missing⟩))
  · rintro conflict compatible
    obtain ⟨roots, records⟩ := (compatibleIff v c).mp compatible
    rcases conflict with ⟨h, banned, required⟩ | ⟨e, missing⟩
    · exact roots h banned required
    · exact missing (records e)

/-- 排除某一项与完整性矛盾，当且仅当该项确实在某个实际根的构成链上。
反向也覆盖未发生任何体验或不存在实际根的退化情形。 -/
theorem singleExclusionIff (v : Reality E Q R) (b : R) :
    (¬ ∃ l, CompleteForSameReality v l ∧ ¬ l.includes b) ↔
    ∃ r, v.actualRoot r ∧ IntrinsicPath v r b := by
  let c : Requirements E Q R := ⟨fun _ => False, fun h => h = b, fun _ _ => True⟩
  have realizes : (∃ l, CompleteForSameReality v l ∧ Meets c l) ↔
      ∃ l, CompleteForSameReality v l ∧ ¬ l.includes b := by
    constructor
    · rintro ⟨l, full, meets⟩
      exact ⟨l, full, meets.2.1 b rfl⟩
    · rintro ⟨l, full, omitted⟩
      exact ⟨l, full, fun _ impossible => impossible.elim,
        fun _ equal => equal ▸ omitted, fun _ => True.intro⟩
  constructor
  · intro refuted
    have conflict := (refutedIffObstruction v c).mp (fun existsLedger => refuted (realizes.mp existsLedger))
    rcases conflict with ⟨h, equal, r, start, path⟩ | ⟨e, missing⟩
    · change h = b at equal
      exact ⟨r, start.elim id False.elim, equal ▸ path⟩
    · exact False.elim (missing ⟨some (v.feltAs e), True.intro, fun _ => rfl⟩)
  · rintro ⟨r, actual, path⟩ ⟨l, full, omitted⟩
    exact omitted (entireIntrinsicPathIncluded v l full r b actual path)

/-- 对任意候选族同时给出反驳。每个候选可以具有不同的具体矛盾见证。 -/
theorem allRefutedIffObstructions {I : Type u} (v : Reality E Q R) (c : I → Requirements E Q R) :
    (¬ ∃ i l, CompleteForSameReality v l ∧ Meets (c i) l) ↔ ∀ i, Obstruction v (c i) := by
  constructor
  · intro excluded i
    apply (refutedIffObstruction v (c i)).mp
    exact fun ⟨l, full, meets⟩ => excluded ⟨i, l, full, meets⟩
  · rintro conflicts ⟨i, l, full, meets⟩
    exact (refutedIffObstruction v (c i)).mpr (conflicts i) ⟨l, full, meets⟩

/-- 枚举完整说明的两个自由参数：额外收录哪些根，以及未发生的体验如何记录。
取构成链闭包并写入实际质感后，每组参数都给出一份完整账本。参数可以重复表示同一账本。 -/
noncomputable def generatedLedger (v : Reality E Q R) (extra : R → Prop)
    (otherRecord : E → Option Q) : Ledger E Q R := by
  classical
  exact ⟨fun h => ∃ r, (v.actualRoot r ∨ extra r) ∧ IntrinsicPath v r h,
    fun e => if v.occurs e then some (v.feltAs e) else otherRecord e⟩

theorem generatedIsComplete (v : Reality E Q R) (extra : R → Prop) (otherRecord : E → Option Q) :
    CompleteForSameReality v (generatedLedger v extra otherRecord) := by
  refine ⟨?_, fun r actual => ⟨r, Or.inl actual, .seed⟩, ?_⟩
  · intro e he
    simp [RetainsSpecificity, generatedLedger, he]
  · rintro r h ⟨start, source, path⟩ edge
    exact ⟨start, source, .step path edge⟩

theorem completeIffGenerated (v : Reality E Q R) (l : Ledger E Q R) :
    CompleteForSameReality v l ↔
      ∃ extra otherRecord, generatedLedger v extra otherRecord = l := by
  constructor
  · intro full
    let g := generatedLedger v l.includes l.record
    have sameRoots : g.includes = l.includes := by
      funext h
      apply propext
      constructor
      · rintro ⟨r, start, path⟩
        have initial := start.elim (full.2.1 r) id
        induction path with
        | seed => exact initial
        | step _ edge ih => exact full.2.2 _ _ ih edge
      · exact fun included => ⟨h, Or.inr included, .seed⟩
    have sameRecord : g.record = l.record := by
      funext e
      by_cases he : v.occurs e
      · simpa [g, generatedLedger, he] using (full.1 e he).symm
      · simp [g, generatedLedger, he]
    refine ⟨l.includes, l.record, ?_⟩
    calc
      g = Ledger.mk g.includes g.record := rfl
      _ = Ledger.mk l.includes l.record := by rw [sameRoots, sameRecord]
      _ = l := rfl
  · rintro ⟨extra, otherRecord, rfl⟩
    exact generatedIsComplete v extra otherRecord

/-- 对任意已经表达为账本谓词的主张都有效，包含跨事件条件、析取与量化。
一个参数组合使其成立即给出反模型。排除它需要证明它对所有参数组合都失败。
这个表示定理不要求候选集有限，也没有给任意谓词提供自动判定算法。 -/
theorem arbitraryClaimRefutedIff (v : Reality E Q R) (claim : Ledger E Q R → Prop) :
    (¬ ∃ l, CompleteForSameReality v l ∧ claim l) ↔
      ∀ extra otherRecord, ¬ claim (generatedLedger v extra otherRecord) := by
  constructor
  · exact fun excluded extra rec holds => excluded ⟨_, generatedIsComplete v extra rec, holds⟩
  · rintro failure ⟨l, full, holds⟩
    obtain ⟨extra, rec, rfl⟩ := (completeIffGenerated v l).mp full
    exact failure extra rec holds

/-- 体验已发生且说明完整时，任何必然否认核心结论的候选主张均被排除。 -/
theorem excludesFamily {I : Type u} (v : Reality E Q R) (l : Ledger E Q R)
    (episode : ∃ e, v.occurs e) (full : CompleteForSameReality v l) (claim : I → Prop)
    (commitment : ∀ i, claim i → ∃ r, v.actualRoot r ∧
      (¬ OnticInternalByResponsibility v l r ∨ StrictAlienByResponsibility v l r)) :
    ¬ ∃ i, claim i := by
  rintro ⟨i, accepted⟩
  obtain ⟨r, actual, challenge⟩ := commitment i accepted
  have established := fromExperienceDirect v episode l full r actual
  exact challenge.elim (fun deny => deny established.1) established.2

/-- 竞争者可以使用自己的基本关系。只需把其所用构成步骤单向翻译到共同现实中。 -/
theorem excludesRivalFamily {I : Type u} (v : Reality E Q R) (l : Ledger E Q R)
    (full : CompleteForSameReality v l) (rival : I → Reality E Q R) (claim : I → Prop)
    (steps : ∀ i, SimulatesSteps (rival i) v)
    (meaning : ∀ i, claim i → ∃ r b, v.actualRoot r ∧ IntrinsicPath (rival i) r b ∧ ¬ l.includes b) :
    ¬ ∃ i, claim i := by
  rintro ⟨i, accepted⟩
  obtain ⟨r, b, actual, path, omitted⟩ := meaning i accepted
  exact neutralWithOutsideBasisExcluded actual full (steps i) (fun _ => claim i)
    (fun _ => ⟨b, path, omitted⟩) accepted

/-! ## 四个具体反驳 -/

theorem experiencedDenialRefutesNoExperience (m : ExperienceOnly.Model) :
    ¬ (Nonempty (ExperienceOnly.Presented m) ∧ ¬ ExperienceOnly.ExperienceFact m) :=
  fun ⟨presented, denial⟩ => denial ((ExperienceOnly.presentedNonemptyIffExperience m).mp presented)

theorem wrongFeelRefutesCompleteness (v : Reality E Q R) (l : Ledger E Q R) {e : E} {q : Q}
    (actual : v.occurs e) (recorded : l.record e = some q) (wrong : q ≠ v.feltAs e) :
    ¬ CompleteForSameReality v l := by
  intro full
  exact wrong (Option.some.inj (recorded.symm.trans (full.1 e actual)))

/-- 该反模型满足“基底可在某次体验缺席时存在”，同时基底与体验有真实联系，因而推翻所声称的全称蕴涵。 -/
theorem persistenceDoesNotImplyAbsoluteIndependence :
    ¬ (∀ (S X E : Type) (existsBasis : S → X → Prop) (occurs : S → E → Prop)
        (qualified : S → Prop) (tie : S → X → E → Prop) (x : X) (e : E),
        (∃ s, existsBasis s x ∧ ¬ occurs s e) →
        IndependenceScope.AbsolutelyUnrelated qualified tie x) := by
  intro rule
  obtain ⟨_, persists, _, _, linked⟩ := IndependenceScope.episodeIndependentButNotAbsolutelyUnrelated
  exact linked (rule Bool Unit Unit IndependenceScope.ExistsBasis IndependenceScope.Episode
    IndependenceScope.Reviewed IndependenceScope.Tie () () persists)

theorem noDerivedLawRepairsCollision {P : Type} (profile : E → P) (feel : E → Q)
    (collision : LawQuality.HasQualitativeCollision profile feel) :
    ¬ ∃ (L : Type u) (law : P → L) (predict : P × L → Q),
      ∀ e, predict (profile e, law (profile e)) = feel e := by
  rintro ⟨_, law, predict, correct⟩
  obtain ⟨a, b, same, different⟩ := collision
  exact different ((correct a).symm.trans ((congrArg (fun p => predict (p, law p)) same).trans (correct b)))

/-! ## 反模型检验结论的范围 -/

/-- “这个根没有更深的、不同的直接根据”有可检验的构成含义。同样的体验、质感、
实际根和账本允许两种关系结构，对这一主张给出相反判断。两者均满足核心结论。
这个谓词只表达“原初”，任何关于“中性”的进一步解读都需要语义论证。 -/
def PrimitiveAt (v : Reality E Q R) (r : R) : Prop :=
  ¬ ∃ h, h ≠ r ∧ v.responsibility h r

theorem primitiveStatusNotFixedByCore :
    let w := withBasis demoReality (fun _ _ => False)
    (∃ e, demoReality.occurs e) ∧ PrimitiveAt w true ∧ ¬ PrimitiveAt demoReality true ∧
    (∀ r, OnticInternalByResponsibility demoReality demoLedger r ∧
          ¬ StrictAlienByResponsibility demoReality demoLedger r) ∧
    (∀ r, OnticInternalByResponsibility w demoLedger r ∧
          ¬ StrictAlienByResponsibility w demoLedger r) := by
  dsimp only
  obtain ⟨_, left, right, _, _⟩ := differentBasesCanShareCore
  exact ⟨⟨(), True.intro⟩, fun ⟨_, _, edge⟩ => edge,
    fun primitive => primitive ⟨false, by decide, rfl, rfl⟩, left, right⟩

end SICIRefutation

#print axioms SICIRefutation.compatibleIff
#print axioms SICIRefutation.refutedIffObstruction
#print axioms SICIRefutation.singleExclusionIff
#print axioms SICIRefutation.allRefutedIffObstructions
#print axioms SICIRefutation.generatedIsComplete
#print axioms SICIRefutation.completeIffGenerated
#print axioms SICIRefutation.arbitraryClaimRefutedIff
#print axioms SICIRefutation.excludesFamily
#print axioms SICIRefutation.excludesRivalFamily
#print axioms SICIRefutation.experiencedDenialRefutesNoExperience
#print axioms SICIRefutation.wrongFeelRefutesCompleteness
#print axioms SICIRefutation.persistenceDoesNotImplyAbsoluteIndependence
#print axioms SICIRefutation.noDerivedLawRepairsCollision
#print axioms SICIRefutation.primitiveStatusNotFixedByCore
