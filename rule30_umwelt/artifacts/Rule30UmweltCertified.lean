import Ruliology.CellularAutomata.Rule30Jen
import Ruliology.CellularAutomata.Rule30Realization
import Ruliology.CellularAutomata.Rule30TwoColumnEntropy
import Ruliology.CellularAutomata.Rule30ApexModels

/-!
# Machine-discovered Rule 30 Umwelt formal certificate (v0.2.0)

Generated automatically by Firewall 2 from the blind discovery and co-resident
Rival CEGAR report. Free of incomplete proofs and compiler-trust tactics; uses
standard Lean 4.35.0 axioms only.
-/

namespace Rule30UmweltCertified

open Ruliology.CellularAutomata
open Rule30Jen Rule30Realization Rule30TwoColumnEntropy Rule30ApexModels

/-! ## 0. Balanced binary lookup trees and power-of-two checker -/

inductive BTree (α : Type) where
  | leaf : α → BTree α
  | node : BTree α → BTree α → BTree α

def BTree.lookup {α : Type} (dflt : α) : Nat → BTree α → Nat → α
  | 0, BTree.leaf v, _ => v
  | d + 1, BTree.node l r, idx =>
    if idx < 2 ^ d then BTree.lookup dflt d l idx else BTree.lookup dflt d r (idx - 2 ^ d)
  | _, _, _ => dflt

def allPow2 (f : Nat → Bool) : Nat → Nat → Bool
  | 0, base => f base
  | d + 1, base => allPow2 f d base && allPow2 f d (base + 2 ^ d)

theorem allPow2_spec (f : Nat → Bool) : ∀ (d base i : Nat),
    i < 2 ^ d → allPow2 f d base = true → f (base + i) = true
  | 0, base, i, hi, h => by
    have hi0 : i = 0 := by omega
    subst hi0
    simpa [allPow2] using h
  | d + 1, base, i, hi, h => by
    have ⟨hL, hR⟩ := (Bool.and_eq_true _ _).mp h
    by_cases hlt : i < 2 ^ d
    · exact allPow2_spec f d base i hlt hL
    · have hi' : i - 2 ^ d < 2 ^ d := by rw [Nat.pow_succ] at hi; omega
      have hrec := allPow2_spec f d (base + 2 ^ d) (i - 2 ^ d) hi' hR
      rwa [show base + 2 ^ d + (i - 2 ^ d) = base + i by omega] at hrec

private def bcons (b : Bool) (rest : Nat) : Nat :=
  (if b then 1 else 0) + 2 * rest

private theorem bcons_lt {b : Bool} {rest k : Nat} (h : rest < 2 ^ k) :
    bcons b rest < 2 ^ (k + 1) := by
  unfold bcons
  rw [Nat.pow_succ]
  cases b <;> simp <;> omega

private theorem testBit_bcons_zero (b : Bool) (rest : Nat) :
    (bcons b rest).testBit 0 = b := by
  unfold bcons
  rw [Nat.testBit_zero]
  cases b <;> simp [Nat.add_mod]

private theorem testBit_bcons_succ (b : Bool) (rest k : Nat) :
    (bcons b rest).testBit (k + 1) = rest.testBit k := by
  unfold bcons
  rw [show k + 1 = 1 + k by omega, ← Nat.testBit_shiftRight, Nat.shiftRight_eq_div_pow]
  simp only [Nat.pow_one]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
      show 2 * rest / 2 = rest by omega]
  · simp only [↓reduceIte, show (1 + 2 * rest) / 2 = rest by omega]

/-! ## 1. Minimized width-6 causal seam quotient cover and physical `twoColCount` bound -/

/-- Number of states in the quotient-minimized width-6 cover automaton. -/
def umweltStateCount : Nat := 185

private def maskTree : BTree Nat :=
  (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 18446744073709551615) (BTree.leaf 17565147692852637891)) (BTree.node (BTree.leaf 14757184152722476236) (BTree.leaf 18175666340074942524))) (BTree.node (BTree.node (BTree.leaf 3689296038180619059) (BTree.leaf 54941234598260931)) (BTree.node (BTree.leaf 868082074056920076) (BTree.leaf 17099862737731644)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 217020518514230019) (BTree.leaf 14754017507706719424)) (BTree.node (BTree.leaf 3472328296227680304) (BTree.leaf 14358742195962675))) (BTree.node (BTree.node (BTree.leaf 54941234598260739) (BTree.leaf 868082022517312512)) (BTree.node (BTree.leaf 17099862737731596) (BTree.leaf 217020505629328128))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 3688451600365388592) (BTree.leaf 13889312360277000192)) (BTree.node (BTree.leaf 57434968783850688) (BTree.leaf 3472328090069250048))) (BTree.node (BTree.node (BTree.leaf 14358742195962672) (BTree.leaf 3675834511163142147)) (BTree.node (BTree.leaf 14703338044652568588) (BTree.leaf 17511104497324179651)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 18162155541192781884) (BTree.leaf 868068828377776128)) (BTree.node (BTree.leaf 217017207044112384) (BTree.leaf 14699763205933108416))) (BTree.node (BTree.node (BTree.leaf 3674940595324846848) (BTree.leaf 13889101250823192576)) (BTree.node (BTree.leaf 3472275312705798144) (BTree.leaf 3688504170765103104)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 14754016683060412416) (BTree.leaf 17294087277345042624)) (BTree.node (BTree.leaf 17294086661276233776) (BTree.leaf 3377751260921868))) (BTree.node (BTree.node (BTree.leaf 844437815230467) (BTree.leaf 3688451407092056835)) (BTree.node (BTree.leaf 918748342970748096) (BTree.leaf 13511005043687472)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 17511104484439277760) (BTree.leaf 18162155489653174320)) (BTree.node (BTree.leaf 898039057232067) (BTree.leaf 14753806453001161932))) (BTree.node (BTree.node (BTree.leaf 13514317265634099) (BTree.leaf 13835071252642925568)) (BTree.node (BTree.leaf 3458767813160731392) (BTree.leaf 216172782164127744))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 918734324197540032) (BTree.leaf 864704374335605772)) (BTree.node (BTree.leaf 216176093583901443) (BTree.leaf 3458818115817713856))) (BTree.node (BTree.node (BTree.leaf 13835269370894401584) (BTree.leaf 3377699721314316)) (BTree.node (BTree.leaf 844424930328579) (BTree.leaf 13510798885257264)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 54096796732895424) (BTree.leaf 13722111276269616)) (BTree.node (BTree.leaf 3390945400458252) (BTree.leaf 847736350114563))) (BTree.node (BTree.node (BTree.leaf 217017219979149315) (BTree.leaf 868068879916597260)) (BTree.node (BTree.leaf 3675835335809446083) (BTree.leaf 14703338250814144572))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 53601242198208) (BTree.leaf 211312592338992)) (BTree.node (BTree.leaf 13248900369420) (BTree.leaf 3312225092355))) (BTree.node (BTree.node (BTree.leaf 864705147429719232) (BTree.leaf 216176080698999552)) (BTree.node (BTree.leaf 918748394498559180) (BTree.leaf 229687098624639795)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 17294931715160064195) (BTree.leaf 17297464412536320060)) (BTree.node (BTree.leaf 864704374335602700) (BTree.leaf 216176093583900675))) (BTree.node (BTree.node (BTree.leaf 3458818115817701568) (BTree.leaf 13835269370894352432)) (BTree.node (BTree.leaf 54095972099174400) (BTree.leaf 13721905117839360))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 3390893860850688) (BTree.leaf 847723465212672)) (BTree.node (BTree.leaf 229687085739541296) (BTree.leaf 3459661728999026691))) (BTree.node (BTree.node (BTree.leaf 13838646915996106764) (BTree.leaf 54254301773611008)) (BTree.node (BTree.leaf 13563575443402752) (BTree.leaf 54044020174749696)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 13511005043687424) (BTree.leaf 3377751260921856)) (BTree.node (BTree.leaf 844437815230464) (BTree.leaf 3688451600365387824))) (BTree.node (BTree.node (BTree.leaf 3675834511163129859) (BTree.leaf 14703338044652519436)) (BTree.node (BTree.leaf 897214423511043) (BTree.leaf 3588857694044172)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 13514304380732208) (BTree.leaf 54096796732895232)) (BTree.node (BTree.leaf 13722111276269568) (BTree.leaf 3390945400458240))) (BTree.node (BTree.node (BTree.leaf 847736350114560) (BTree.leaf 918748394497772748)) (BTree.node (BTree.leaf 229687098624442419) (BTree.leaf 3459662553632735427)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 13838647122154487868) (BTree.leaf 14753806401462340800)) (BTree.node (BTree.leaf 3688451600365585200) (BTree.leaf 17511103672690470915))) (BTree.node (BTree.node (BTree.leaf 18162155335034400780) (BTree.leaf 845262499086531)) (BTree.node (BTree.leaf 16888756505149500) (BTree.leaf 13511018730750003))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 13514303575425840) (BTree.leaf 897214373179395)) (BTree.node (BTree.leaf 3588857492717580) (BTree.leaf 51539607564))) (BTree.node (BTree.node (BTree.leaf 12884901891) (BTree.leaf 3377699721314304)) (BTree.node (BTree.leaf 844424930328576) (BTree.leaf 54043195541028864)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 13510798885257216) (BTree.leaf 14699973487531917312)) (BTree.node (BTree.leaf 3674993371882979328) (BTree.leaf 17294086455935692800))) (BTree.node (BTree.node (BTree.leaf 54888458040115395) (BTree.leaf 14355443661078579)) (BTree.node (BTree.leaf 217017207094247424) (BTree.leaf 13835322762719195328)))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 3459028602772844592) (BTree.leaf 17294087277345030336)) (BTree.node (BTree.leaf 17294086661276184624) (BTree.leaf 3675834498278227968))) (BTree.node (BTree.node (BTree.leaf 14703337993112911872) (BTree.leaf 918748342958951616)) (BTree.node (BTree.leaf 229687085739737904) (BTree.leaf 13836166375900508163)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 3462406147874549772) (BTree.leaf 14699762432839781388)) (BTree.node (BTree.leaf 3674940608209945347) (BTree.leaf 17510260059509158080))) (BTree.node (BTree.node (BTree.leaf 18158777789932695600) (BTree.leaf 13836114423976083651)) (BTree.node (BTree.leaf 3462195247800397884) (BTree.leaf 17294086452711309312))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 17294086455117754368) (BTree.leaf 54888458040115203)) (BTree.node (BTree.leaf 16888756505149452) (BTree.leaf 14355443661078576))) (BTree.node (BTree.node (BTree.leaf 13835269164735922176) (BTree.leaf 3458817291183980544)) (BTree.node (BTree.leaf 216176080698998784) (BTree.leaf 864704322795995136)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 13245679143948) (BTree.leaf 3311419785987)) (BTree.node (BTree.leaf 53601191866560) (BTree.leaf 14052287206140199107))) (BTree.node (BTree.node (BTree.leaf 4326886376456859708) (BTree.leaf 52776608477184)) (BTree.node (BTree.leaf 211106433908736) (BTree.leaf 14699762381300173824)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 3674940595325043456) (BTree.leaf 17510259234875437056)) (BTree.node (BTree.leaf 18158777583774265344) (BTree.leaf 3688451613250290483))) (BTree.node (BTree.node (BTree.leaf 3675835335796863171) (BTree.leaf 14052287193255297216)) (BTree.node (BTree.leaf 4326886324917252144) (BTree.leaf 13194139536384)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 3298534884096) (BTree.leaf 229687085739540528)) (BTree.node (BTree.leaf 3459661728999014403) (BTree.leaf 13838646915996057612))) (BTree.node (BTree.node (BTree.leaf 14699762432838994956) (BTree.leaf 3674940608209748739)) (BTree.node (BTree.leaf 3674990897981829312) (BTree.leaf 14699960499550863408))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 17294931715160076483) (BTree.leaf 17297464412536369212)) (BTree.node (BTree.leaf 13835321938085474304) (BTree.leaf 3459028396614414336))) (BTree.node (BTree.node (BTree.leaf 229687098624443187) (BTree.leaf 3459662553632747715)) (BTree.node (BTree.leaf 13838647122154537020) (BTree.leaf 17294930890526355459)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 17297464206377938956) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))))))

private def weightTree : BTree Nat :=
  (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1000000) (BTree.leaf 735330)) (BTree.node (BTree.leaf 426145) (BTree.leaf 611287))) (BTree.node (BTree.node (BTree.leaf 573855) (BTree.leaf 603680)) (BTree.node (BTree.leaf 258095) (BTree.leaf 489896)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 373867) (BTree.leaf 269307)) (BTree.node (BTree.leaf 199988) (BTree.leaf 539016))) (BTree.node (BTree.node (BTree.leaf 560370) (BTree.leaf 193255)) (BTree.node (BTree.leaf 463231) (BTree.leaf 199751))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 336342) (BTree.leaf 190495)) (BTree.node (BTree.leaf 396097) (BTree.leaf 129476))) (BTree.node (BTree.node (BTree.leaf 433530) (BTree.leaf 466023)) (BTree.node (BTree.leaf 411299) (BTree.leaf 707110)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 557753) (BTree.leaf 168766)) (BTree.node (BTree.leaf 122606) (BTree.leaf 215884))) (BTree.node (BTree.node (BTree.leaf 237611) (BTree.leaf 157988)) (BTree.node (BTree.leaf 99410) (BTree.leaf 222201)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 246538) (BTree.leaf 398784)) (BTree.node (BTree.leaf 390483) (BTree.leaf 199988))) (BTree.node (BTree.node (BTree.leaf 247030) (BTree.leaf 503343)) (BTree.node (BTree.leaf 167477) (BTree.leaf 136354)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 531233) (BTree.leaf 486097)) (BTree.node (BTree.leaf 537460) (BTree.leaf 355634))) (BTree.node (BTree.node (BTree.leaf 483904) (BTree.leaf 193516)) (BTree.node (BTree.leaf 202514) (BTree.leaf 147157))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 140553) (BTree.leaf 187583)) (BTree.node (BTree.leaf 319013) (BTree.leaf 230733))) (BTree.node (BTree.node (BTree.leaf 326849) (BTree.leaf 177222)) (BTree.node (BTree.leaf 193516) (BTree.leaf 92724)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 267134) (BTree.leaf 254286)) (BTree.node (BTree.leaf 239502) (BTree.leaf 339028))) (BTree.node (BTree.node (BTree.leaf 336546) (BTree.leaf 243138)) (BTree.node (BTree.leaf 633500) (BTree.leaf 547653))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 293638) (BTree.leaf 321000)) (BTree.node (BTree.leaf 286216) (BTree.leaf 385172))) (BTree.node (BTree.node (BTree.leaf 101257) (BTree.leaf 136354)) (BTree.node (BTree.leaf 324315) (BTree.leaf 510221)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 617594) (BTree.leaf 517942)) (BTree.node (BTree.leaf 172627) (BTree.leaf 281482))) (BTree.node (BTree.node (BTree.leaf 202514) (BTree.leaf 272708)) (BTree.node (BTree.leaf 172957) (BTree.leaf 172365))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 164912) (BTree.leaf 164912)) (BTree.node (BTree.leaf 272708) (BTree.leaf 376506))) (BTree.node (BTree.node (BTree.leaf 372095) (BTree.leaf 117932)) (BTree.node (BTree.leaf 99657) (BTree.leaf 124167)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 109689) (BTree.leaf 136354)) (BTree.node (BTree.leaf 140387) (BTree.leaf 292713))) (BTree.node (BTree.node (BTree.leaf 437803) (BTree.leaf 357765)) (BTree.node (BTree.leaf 436203) (BTree.leaf 353542)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 301245) (BTree.leaf 223824)) (BTree.node (BTree.leaf 227621) (BTree.leaf 199751))) (BTree.node (BTree.node (BTree.leaf 233542) (BTree.leaf 253804)) (BTree.node (BTree.leaf 417836) (BTree.leaf 449544)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 454308) (BTree.leaf 361305)) (BTree.node (BTree.leaf 399739) (BTree.leaf 656517))) (BTree.node (BTree.node (BTree.leaf 540775) (BTree.leaf 437803)) (BTree.node (BTree.leaf 379492) (BTree.leaf 390483))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 237611) (BTree.leaf 346687)) (BTree.node (BTree.leaf 313844) (BTree.leaf 129476))) (BTree.node (BTree.node (BTree.leaf 190495) (BTree.leaf 101257)) (BTree.node (BTree.leaf 70751) (BTree.leaf 73300)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 54433) (BTree.leaf 193004)) (BTree.node (BTree.leaf 193981) (BTree.leaf 319971))) (BTree.node (BTree.node (BTree.leaf 504024) (BTree.leaf 447018)) (BTree.node (BTree.leaf 160668) (BTree.leaf 368964)))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 317920) (BTree.leaf 370564)) (BTree.node (BTree.leaf 336342) (BTree.leaf 261925))) (BTree.node (BTree.node (BTree.leaf 286109) (BTree.leaf 259475)) (BTree.node (BTree.leaf 336105) (BTree.leaf 537181)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 443321) (BTree.leaf 372721)) (BTree.node (BTree.leaf 475123) (BTree.leaf 491508))) (BTree.node (BTree.node (BTree.leaf 446526) (BTree.leaf 516337)) (BTree.node (BTree.leaf 399976) (BTree.leaf 291751))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 265831) (BTree.leaf 460713)) (BTree.node (BTree.leaf 352827) (BTree.leaf 340375))) (BTree.node (BTree.node (BTree.leaf 136354) (BTree.leaf 101257)) (BTree.node (BTree.leaf 92724) (BTree.leaf 73300)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 168991) (BTree.leaf 283915)) (BTree.node (BTree.leaf 200914) (BTree.leaf 605854))) (BTree.node (BTree.node (BTree.leaf 443126) (BTree.leaf 192381)) (BTree.node (BTree.leaf 184646) (BTree.leaf 307881)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 301008) (BTree.leaf 412696)) (BTree.node (BTree.leaf 376014) (BTree.leaf 519001))) (BTree.node (BTree.node (BTree.leaf 567279) (BTree.leaf 429976)) (BTree.node (BTree.leaf 368754) (BTree.leaf 70751)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 101257) (BTree.leaf 229079)) (BTree.node (BTree.leaf 348287) (BTree.leaf 317954))) (BTree.node (BTree.node (BTree.leaf 302210) (BTree.leaf 420270)) (BTree.node (BTree.leaf 323458) (BTree.leaf 382892))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 645814) (BTree.leaf 572083)) (BTree.node (BTree.leaf 290151) (BTree.leaf 247408))) (BTree.node (BTree.node (BTree.leaf 455367) (BTree.leaf 477763)) (BTree.node (BTree.leaf 508449) (BTree.leaf 567001)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 501571) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))))))

private def stepTree0 : BTree (Option Nat) :=
  (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (some 1)) (BTree.leaf (some 5))) (BTree.node (BTree.leaf none) (BTree.leaf (some 9)))) (BTree.node (BTree.node (BTree.leaf (some 1)) (BTree.leaf (some 12))) (BTree.node (BTree.leaf none) (BTree.leaf (some 17))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 21)) (BTree.leaf none)) (BTree.node (BTree.leaf (some 9)) (BTree.leaf (some 23)))) (BTree.node (BTree.node (BTree.leaf (some 12)) (BTree.leaf none)) (BTree.node (BTree.leaf (some 29)) (BTree.leaf (some 31)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (some 33)) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf (some 38)))) (BTree.node (BTree.node (BTree.leaf (some 40)) (BTree.leaf (some 5))) (BTree.node (BTree.leaf none) (BTree.leaf (some 42))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 9)) (BTree.leaf none)) (BTree.node (BTree.leaf (some 47)) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf (some 51)) (BTree.leaf none)) (BTree.node (BTree.leaf (some 48)) (BTree.leaf (some 56))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 38))) (BTree.node (BTree.leaf (some 9)) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf (some 60)) (BTree.leaf (some 62))) (BTree.node (BTree.leaf none) (BTree.leaf (some 17))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 64)) (BTree.leaf (some 9))) (BTree.node (BTree.leaf (some 12)) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf (some 72)) (BTree.leaf none)) (BTree.node (BTree.leaf (some 76)) (BTree.leaf (some 78)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf (some 83)) (BTree.leaf (some 38)))) (BTree.node (BTree.node (BTree.leaf (some 17)) (BTree.leaf none)) (BTree.node (BTree.leaf (some 75)) (BTree.leaf (some 85))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 87)) (BTree.leaf (some 17))) (BTree.node (BTree.leaf none) (BTree.leaf (some 92)))) (BTree.node (BTree.node (BTree.leaf (some 94)) (BTree.leaf none)) (BTree.node (BTree.leaf (some 5)) (BTree.leaf (some 17)))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (some 97)) (BTree.leaf (some 17))) (BTree.node (BTree.leaf none) (BTree.leaf (some 103)))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 19))) (BTree.node (BTree.leaf none) (BTree.leaf (some 107))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 109)) (BTree.leaf (some 9))) (BTree.node (BTree.leaf none) (BTree.leaf (some 113)))) (BTree.node (BTree.node (BTree.leaf (some 68)) (BTree.leaf (some 17))) (BTree.node (BTree.leaf (some 87)) (BTree.leaf (some 119)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 122))) (BTree.node (BTree.leaf (some 123)) (BTree.leaf (some 124)))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf (some 87)) (BTree.leaf none)))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 29)) (BTree.leaf none)) (BTree.node (BTree.leaf (some 126)) (BTree.leaf (some 127)))) (BTree.node (BTree.node (BTree.leaf (some 42)) (BTree.leaf none)) (BTree.node (BTree.leaf (some 12)) (BTree.leaf none)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (some 129)) (BTree.leaf (some 87))) (BTree.node (BTree.leaf (some 29)) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf (some 131)) (BTree.leaf none)) (BTree.node (BTree.leaf (some 135)) (BTree.leaf (some 109))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 17)) (BTree.leaf none)) (BTree.node (BTree.leaf (some 139)) (BTree.leaf (some 5)))) (BTree.node (BTree.node (BTree.leaf (some 38)) (BTree.leaf (some 94))) (BTree.node (BTree.leaf (some 17)) (BTree.leaf (some 141)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (some 143)) (BTree.leaf (some 145))) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf (some 36)) (BTree.leaf none)) (BTree.node (BTree.leaf (some 150)) (BTree.leaf none)))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 119)) (BTree.leaf none)) (BTree.node (BTree.leaf (some 154)) (BTree.leaf (some 38)))) (BTree.node (BTree.node (BTree.leaf (some 94)) (BTree.leaf (some 155))) (BTree.node (BTree.leaf (some 157)) (BTree.leaf (some 87))))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (some 9)) (BTree.leaf (some 68))) (BTree.node (BTree.leaf (some 9)) (BTree.leaf (some 64)))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf (some 161)) (BTree.leaf (some 145))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 38)) (BTree.leaf none)) (BTree.node (BTree.leaf (some 164)) (BTree.leaf (some 56)))) (BTree.node (BTree.node (BTree.leaf (some 9)) (BTree.leaf (some 60))) (BTree.node (BTree.leaf (some 9)) (BTree.leaf (some 68)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (some 38)) (BTree.leaf (some 94))) (BTree.node (BTree.leaf (some 29)) (BTree.leaf (some 165)))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 68))) (BTree.node (BTree.leaf (some 86)) (BTree.leaf none)))) (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 170))) (BTree.node (BTree.leaf (some 87)) (BTree.leaf (some 94)))) (BTree.node (BTree.node (BTree.leaf (some 9)) (BTree.leaf (some 97))) (BTree.node (BTree.leaf none) (BTree.leaf none)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (some 174)) (BTree.leaf (some 56))) (BTree.node (BTree.leaf (some 38)) (BTree.leaf (some 176)))) (BTree.node (BTree.node (BTree.leaf (some 5)) (BTree.leaf (some 157))) (BTree.node (BTree.leaf (some 9)) (BTree.leaf none)))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 149)) (BTree.leaf (some 178))) (BTree.node (BTree.leaf (some 109)) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 181))) (BTree.node (BTree.leaf (some 56)) (BTree.leaf (some 17)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (some 124)) (BTree.leaf (some 9))) (BTree.node (BTree.leaf (some 87)) (BTree.leaf (some 38)))) (BTree.node (BTree.node (BTree.leaf (some 183)) (BTree.leaf (some 124))) (BTree.node (BTree.leaf (some 17)) (BTree.leaf (some 124))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 38)) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none)))) (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none)))) (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none)))) (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none)))) (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none)))))))))

private def stepTree1 : BTree (Option Nat) :=
  (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (some 2)) (BTree.leaf (some 6))) (BTree.node (BTree.leaf (some 2)) (BTree.leaf (some 2)))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 13))) (BTree.node (BTree.leaf (some 9)) (BTree.leaf (some 18))))) (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 6))) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf (some 25)) (BTree.leaf (some 27))) (BTree.node (BTree.leaf (some 18)) (BTree.leaf none))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 35))) (BTree.node (BTree.leaf (some 2)) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf (some 2)) (BTree.leaf (some 6))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 43)) (BTree.leaf (some 45))) (BTree.node (BTree.leaf none) (BTree.leaf (some 49)))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 53))) (BTree.node (BTree.leaf none) (BTree.leaf none)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (some 58)) (BTree.leaf (some 6))) (BTree.node (BTree.leaf (some 35)) (BTree.leaf (some 9)))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf (some 13)) (BTree.leaf none)))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 6)) (BTree.leaf (some 66))) (BTree.node (BTree.leaf (some 68)) (BTree.leaf (some 70)))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 74))) (BTree.node (BTree.leaf none) (BTree.leaf none))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (some 80)) (BTree.leaf (some 38))) (BTree.node (BTree.leaf none) (BTree.leaf (some 68)))) (BTree.node (BTree.node (BTree.leaf (some 35)) (BTree.leaf (some 27))) (BTree.node (BTree.leaf none) (BTree.leaf none)))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 13)) (BTree.leaf (some 89))) (BTree.node (BTree.leaf (some 9)) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 9))) (BTree.node (BTree.leaf (some 13)) (BTree.leaf (some 2)))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (some 68)) (BTree.leaf (some 99))) (BTree.node (BTree.leaf (some 101)) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf (some 68)) (BTree.leaf none)) (BTree.node (BTree.leaf (some 105)) (BTree.leaf none)))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 6)) (BTree.leaf (some 43))) (BTree.node (BTree.leaf (some 38)) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf (some 68)) (BTree.leaf (some 115))) (BTree.node (BTree.leaf (some 117)) (BTree.leaf (some 89)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (some 121)) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf (some 2)) (BTree.leaf (some 89))) (BTree.node (BTree.leaf none) (BTree.leaf (some 25))))) (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 17))) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 43))) (BTree.node (BTree.leaf none) (BTree.leaf (some 18))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 25))) (BTree.node (BTree.leaf (some 89)) (BTree.leaf (some 32)))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 133))) (BTree.node (BTree.leaf none) (BTree.leaf (some 68))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 43)) (BTree.leaf (some 137))) (BTree.node (BTree.leaf none) (BTree.leaf (some 35)))) (BTree.node (BTree.node (BTree.leaf (some 2)) (BTree.leaf (some 68))) (BTree.node (BTree.leaf (some 9)) (BTree.leaf none))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf (some 18)) (BTree.leaf (some 38)))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 148))) (BTree.node (BTree.leaf none) (BTree.leaf (some 117))))) (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 152))) (BTree.node (BTree.leaf none) (BTree.leaf (some 35)))) (BTree.node (BTree.node (BTree.leaf (some 13)) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf (some 6))))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (some 89)) (BTree.leaf (some 6))) (BTree.node (BTree.leaf (some 115)) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf (some 66)) (BTree.leaf (some 159))) (BTree.node (BTree.leaf none) (BTree.leaf (some 35))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 18)) (BTree.leaf (some 43))) (BTree.node (BTree.leaf none) (BTree.leaf (some 6)))) (BTree.node (BTree.node (BTree.leaf (some 58)) (BTree.leaf (some 6))) (BTree.node (BTree.leaf (some 9)) (BTree.leaf (some 35)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (some 115)) (BTree.leaf (some 25))) (BTree.node (BTree.leaf (some 9)) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf (some 115)) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf (some 167))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 38)) (BTree.leaf none)) (BTree.node (BTree.leaf (some 68)) (BTree.leaf (some 6)))) (BTree.node (BTree.node (BTree.leaf (some 9)) (BTree.leaf none)) (BTree.node (BTree.leaf (some 99)) (BTree.leaf (some 172))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 35))) (BTree.node (BTree.leaf (some 58)) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf (some 68)) (BTree.leaf (some 6))) (BTree.node (BTree.leaf (some 45)) (BTree.leaf (some 151))))) (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf (some 43)))) (BTree.node (BTree.node (BTree.leaf (some 101)) (BTree.leaf none)) (BTree.node (BTree.leaf (some 68)) (BTree.leaf (some 58)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (some 6)) (BTree.leaf (some 2))) (BTree.node (BTree.leaf (some 35)) (BTree.leaf (some 89)))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 68))) (BTree.node (BTree.leaf (some 2)) (BTree.leaf (some 35))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 2)) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none)))) (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none)))) (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none)))) (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none)))) (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none)))))))))

private def stepTree2 : BTree (Option Nat) :=
  (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (some 3)) (BTree.leaf (some 7))) (BTree.node (BTree.leaf none) (BTree.leaf (some 10)))) (BTree.node (BTree.node (BTree.leaf (some 3)) (BTree.leaf (some 14))) (BTree.node (BTree.leaf none) (BTree.leaf (some 19))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 22)) (BTree.leaf none)) (BTree.node (BTree.leaf (some 10)) (BTree.leaf (some 24)))) (BTree.node (BTree.node (BTree.leaf (some 14)) (BTree.leaf none)) (BTree.node (BTree.leaf (some 30)) (BTree.leaf (some 32)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (some 34)) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf (some 39)))) (BTree.node (BTree.node (BTree.leaf (some 41)) (BTree.leaf (some 7))) (BTree.node (BTree.leaf none) (BTree.leaf (some 7))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 10)) (BTree.leaf none)) (BTree.node (BTree.leaf (some 48)) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf (some 52)) (BTree.leaf none)) (BTree.node (BTree.leaf (some 55)) (BTree.leaf (some 57))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 39))) (BTree.node (BTree.leaf (some 10)) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf (some 61)) (BTree.leaf (some 63))) (BTree.node (BTree.leaf none) (BTree.leaf (some 19))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 65)) (BTree.leaf (some 10))) (BTree.node (BTree.leaf (some 14)) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf (some 73)) (BTree.leaf none)) (BTree.node (BTree.leaf (some 77)) (BTree.leaf (some 79)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf (some 84)) (BTree.leaf (some 39)))) (BTree.node (BTree.node (BTree.leaf (some 19)) (BTree.leaf none)) (BTree.node (BTree.leaf (some 74)) (BTree.leaf (some 86))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 88)) (BTree.leaf (some 19))) (BTree.node (BTree.leaf none) (BTree.leaf (some 93)))) (BTree.node (BTree.node (BTree.leaf (some 95)) (BTree.leaf none)) (BTree.node (BTree.leaf (some 7)) (BTree.leaf (some 19)))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (some 98)) (BTree.leaf (some 19))) (BTree.node (BTree.leaf none) (BTree.leaf (some 104)))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 17))) (BTree.node (BTree.leaf none) (BTree.leaf (some 108))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 110)) (BTree.leaf (some 10))) (BTree.node (BTree.leaf none) (BTree.leaf (some 114)))) (BTree.node (BTree.node (BTree.leaf (some 39)) (BTree.leaf (some 19))) (BTree.node (BTree.leaf (some 88)) (BTree.leaf (some 120)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 121))) (BTree.node (BTree.leaf (some 123)) (BTree.leaf (some 110)))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf (some 88)) (BTree.leaf none)))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 30)) (BTree.leaf none)) (BTree.node (BTree.leaf (some 25)) (BTree.leaf (some 128)))) (BTree.node (BTree.node (BTree.leaf (some 7)) (BTree.leaf none)) (BTree.node (BTree.leaf (some 14)) (BTree.leaf none)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (some 130)) (BTree.leaf (some 88))) (BTree.node (BTree.leaf (some 30)) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf (some 132)) (BTree.leaf none)) (BTree.node (BTree.leaf (some 136)) (BTree.leaf (some 110))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 19)) (BTree.leaf none)) (BTree.node (BTree.leaf (some 140)) (BTree.leaf (some 7)))) (BTree.node (BTree.node (BTree.leaf (some 39)) (BTree.leaf (some 95))) (BTree.node (BTree.leaf (some 19)) (BTree.leaf (some 142)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (some 144)) (BTree.leaf (some 146))) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf (some 35)) (BTree.leaf none)) (BTree.node (BTree.leaf (some 151)) (BTree.leaf none)))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 120)) (BTree.leaf none)) (BTree.node (BTree.leaf (some 57)) (BTree.leaf (some 39)))) (BTree.node (BTree.node (BTree.leaf (some 95)) (BTree.leaf (some 156))) (BTree.node (BTree.leaf (some 158)) (BTree.leaf (some 88))))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (some 10)) (BTree.leaf (some 39))) (BTree.node (BTree.leaf (some 10)) (BTree.leaf (some 65)))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf (some 162)) (BTree.leaf (some 146))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 39)) (BTree.leaf none)) (BTree.node (BTree.leaf (some 63)) (BTree.leaf (some 57)))) (BTree.node (BTree.node (BTree.leaf (some 10)) (BTree.leaf (some 61))) (BTree.node (BTree.leaf (some 10)) (BTree.leaf (some 39)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (some 39)) (BTree.leaf (some 95))) (BTree.node (BTree.leaf (some 30)) (BTree.leaf (some 166)))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 39))) (BTree.node (BTree.leaf (some 85)) (BTree.leaf none)))) (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 171))) (BTree.node (BTree.leaf (some 88)) (BTree.leaf (some 95)))) (BTree.node (BTree.node (BTree.leaf (some 10)) (BTree.leaf (some 98))) (BTree.node (BTree.leaf none) (BTree.leaf none)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (some 175)) (BTree.leaf (some 57))) (BTree.node (BTree.leaf (some 39)) (BTree.leaf (some 177)))) (BTree.node (BTree.node (BTree.leaf (some 7)) (BTree.leaf (some 158))) (BTree.node (BTree.leaf (some 10)) (BTree.leaf none)))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 148)) (BTree.leaf (some 179))) (BTree.node (BTree.leaf (some 110)) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 182))) (BTree.node (BTree.leaf (some 57)) (BTree.leaf (some 19)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (some 110)) (BTree.leaf (some 10))) (BTree.node (BTree.leaf (some 88)) (BTree.leaf (some 39)))) (BTree.node (BTree.node (BTree.leaf (some 184)) (BTree.leaf (some 110))) (BTree.node (BTree.leaf (some 19)) (BTree.leaf (some 110))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 39)) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none)))) (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none)))) (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none)))) (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none)))) (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none)))))))))

private def stepTree3 : BTree (Option Nat) :=
  (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (some 4)) (BTree.leaf (some 8))) (BTree.node (BTree.leaf (some 4)) (BTree.leaf (some 11)))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 15))) (BTree.node (BTree.leaf (some 16)) (BTree.leaf (some 20))))) (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 8))) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf (some 26)) (BTree.leaf (some 28))) (BTree.node (BTree.leaf (some 20)) (BTree.leaf none))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 36))) (BTree.node (BTree.leaf (some 37)) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf (some 11)) (BTree.leaf (some 8))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 44)) (BTree.leaf (some 46))) (BTree.node (BTree.leaf none) (BTree.leaf (some 50)))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 54))) (BTree.node (BTree.leaf none) (BTree.leaf none)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (some 59)) (BTree.leaf (some 8))) (BTree.node (BTree.leaf (some 36)) (BTree.leaf (some 10)))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf (some 15)) (BTree.leaf none)))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 8)) (BTree.leaf (some 67))) (BTree.node (BTree.leaf (some 69)) (BTree.leaf (some 71)))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 75))) (BTree.node (BTree.leaf none) (BTree.leaf none))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (some 81)) (BTree.leaf (some 82))) (BTree.node (BTree.leaf none) (BTree.leaf (some 69)))) (BTree.node (BTree.node (BTree.leaf (some 36)) (BTree.leaf (some 10))) (BTree.node (BTree.leaf none) (BTree.leaf none)))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 15)) (BTree.leaf (some 90))) (BTree.node (BTree.leaf (some 91)) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 96))) (BTree.node (BTree.leaf (some 15)) (BTree.leaf (some 11)))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (some 69)) (BTree.leaf (some 100))) (BTree.node (BTree.leaf (some 102)) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf (some 69)) (BTree.leaf none)) (BTree.node (BTree.leaf (some 106)) (BTree.leaf none)))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 8)) (BTree.leaf (some 111))) (BTree.node (BTree.leaf (some 112)) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf (some 69)) (BTree.leaf (some 116))) (BTree.node (BTree.leaf (some 118)) (BTree.leaf (some 90)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (some 122)) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf (some 125)) (BTree.leaf (some 90))) (BTree.node (BTree.leaf none) (BTree.leaf (some 26))))) (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 19))) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 44))) (BTree.node (BTree.leaf none) (BTree.leaf (some 20))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 26))) (BTree.node (BTree.leaf (some 90)) (BTree.leaf (some 31)))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 134))) (BTree.node (BTree.leaf none) (BTree.leaf (some 69))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 111)) (BTree.leaf (some 138))) (BTree.node (BTree.leaf none) (BTree.leaf (some 36)))) (BTree.node (BTree.node (BTree.leaf (some 11)) (BTree.leaf (some 69))) (BTree.node (BTree.leaf (some 96)) (BTree.leaf none))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf (some 147)) (BTree.leaf (some 39)))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 149))) (BTree.node (BTree.leaf none) (BTree.leaf (some 118))))) (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 153))) (BTree.node (BTree.leaf none) (BTree.leaf (some 36)))) (BTree.node (BTree.node (BTree.leaf (some 15)) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf (some 8))))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (some 90)) (BTree.leaf (some 8))) (BTree.node (BTree.leaf (some 116)) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf (some 67)) (BTree.leaf (some 160))) (BTree.node (BTree.leaf none) (BTree.leaf (some 36))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 147)) (BTree.leaf (some 163))) (BTree.node (BTree.leaf none) (BTree.leaf (some 8)))) (BTree.node (BTree.node (BTree.leaf (some 59)) (BTree.leaf (some 8))) (BTree.node (BTree.leaf (some 10)) (BTree.leaf (some 36)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (some 116)) (BTree.leaf (some 26))) (BTree.node (BTree.leaf (some 96)) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf (some 116)) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf (some 168))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 169)) (BTree.leaf none)) (BTree.node (BTree.leaf (some 69)) (BTree.leaf (some 8)))) (BTree.node (BTree.node (BTree.leaf (some 96)) (BTree.leaf none)) (BTree.node (BTree.leaf (some 100)) (BTree.leaf (some 173))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 36))) (BTree.node (BTree.leaf (some 59)) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf (some 69)) (BTree.leaf (some 8))) (BTree.node (BTree.leaf (some 46)) (BTree.leaf (some 150))))) (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf (some 111)))) (BTree.node (BTree.node (BTree.leaf (some 180)) (BTree.leaf none)) (BTree.node (BTree.leaf (some 69)) (BTree.leaf (some 59)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (some 8)) (BTree.leaf (some 125))) (BTree.node (BTree.leaf (some 36)) (BTree.leaf (some 90)))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf (some 69))) (BTree.node (BTree.leaf (some 125)) (BTree.leaf (some 36))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (some 125)) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none)))) (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none)))) (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none)))) (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none)))) (BTree.node (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none))) (BTree.node (BTree.node (BTree.leaf none) (BTree.leaf none)) (BTree.node (BTree.leaf none) (BTree.leaf none)))))))))

/-- Union strip bitmask (over 64 length-6 eastern strips) for quotient state `s`. -/
def umweltMask (s : Nat) : Nat :=
  if s < umweltStateCount then BTree.lookup 0 8 maskTree s else 0

/-- Integer Perron super-eigenvector weights certifying growth base `2347/1000`. -/
def umweltWeight (s : Nat) : Nat :=
  if s < umweltStateCount then BTree.lookup 0 8 weightTree s else 0

/-- Deterministic transition function over anonymized seam symbols `0..3` (`b0*2 + b1`). -/
def umweltStep (s sym : Nat) : Option Nat :=
  if s < umweltStateCount then
    match sym with
    | 0 => BTree.lookup none 8 stepTree0 s
    | 1 => BTree.lookup none 8 stepTree1 s
    | 2 => BTree.lookup none 8 stepTree2 s
    | 3 => BTree.lookup none 8 stepTree3 s
    | _ => none
  else none

/-- Encode a two-column pair `(b0, b1)` as an anonymized seam symbol in `0..3`. -/
def symOfPair (b0 b1 : Bool) : Nat :=
  (if b0 then 2 else 0) + (if b1 then 1 else 0)

theorem symOfPair_lt (b0 b1 : Bool) : symOfPair b0 b1 < 4 := by
  cases b0 <;> cases b1 <;> decide

/-- Check whether eastern strip `st` matches seam symbol `sym` on sites 0 and 1. -/
def stripMatchesSym (st sym : Nat) : Bool :=
  let b0 := (sym >>> 1) &&& 1
  let b1 := sym &&& 1
  ((st &&& 1) == b0) && (((st >>> 1) &&& 1) == b1)

def packW (b0 b1 b2 b3 b4 b5 : Bool) : Nat :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)

def singleStripMask (sym st : Nat) : Nat :=
  if stripMatchesSym st sym then
    let bit1 := (((st >>> 0) &&& 1) ^^^ (((st >>> 1) &&& 1) ||| ((st >>> 2) &&& 1))) <<< 1
    let bit2 := (((st >>> 1) &&& 1) ^^^ (((st >>> 2) &&& 1) ||| ((st >>> 3) &&& 1))) <<< 2
    let bit3 := (((st >>> 2) &&& 1) ^^^ (((st >>> 3) &&& 1) ||| ((st >>> 4) &&& 1))) <<< 3
    let bit4 := (((st >>> 3) &&& 1) ^^^ (((st >>> 4) &&& 1) ||| ((st >>> 5) &&& 1))) <<< 4
    let mid := bit1 ||| bit2 ||| bit3 ||| bit4
    let lE := (st >>> 4) &&& 1
    let cE := (st >>> 5) &&& 1
    let mv0 := mid ||| ((lE ^^^ cE) <<< 5)
    let mv1 := mid ||| ((lE ^^^ (cE ||| 1)) <<< 5)
    (1 <<< mv0) ||| (1 <<< (mv0 ||| 1)) ||| (1 <<< mv1) ||| (1 <<< (mv1 ||| 1))
  else 0

private theorem packStep_tbl_ok :
    allPow2 (fun code =>
      let b0 := code.testBit 0
      let b1 := code.testBit 1
      let b2 := code.testBit 2
      let b3 := code.testBit 3
      let b4 := code.testBit 4
      let b5 := code.testBit 5
      let bNew0 := code.testBit 6
      let rIn := code.testBit 7
      let s := packW b0 b1 b2 b3 b4 b5
      let sNext := packW bNew0 (rule b0 b1 b2) (rule b1 b2 b3) (rule b2 b3 b4) (rule b3 b4 b5) (rule b4 b5 rIn)
      decide (s < 64) &&
      stripMatchesSym s (symOfPair b0 b1) &&
      (singleStripMask (symOfPair b0 b1) s).testBit sNext) 8 0 = true := by decide +kernel

private theorem packW_step_mem (b0 b1 b2 b3 b4 b5 bNew0 rIn : Bool) :
    let s := packW b0 b1 b2 b3 b4 b5
    let sNext := packW bNew0 (rule b0 b1 b2) (rule b1 b2 b3) (rule b2 b3 b4) (rule b3 b4 b5) (rule b4 b5 rIn)
    s < 64 ∧
    stripMatchesSym s (symOfPair b0 b1) = true ∧
    (singleStripMask (symOfPair b0 b1) s).testBit sNext = true := by
  let code := (bcons b0 (bcons b1 (bcons b2 (bcons b3 (bcons b4 (bcons b5 (bcons bNew0 (bcons rIn 0))))))))
  have hlt : code < 2 ^ 8 := (bcons_lt (bcons_lt (bcons_lt (bcons_lt (bcons_lt (bcons_lt (bcons_lt (bcons_lt Nat.zero_lt_one))))))))
  have htbl := allPow2_spec _ 8 0 code hlt packStep_tbl_ok
  rw [Nat.zero_add] at htbl
  simp only [code, testBit_bcons_zero, testBit_bcons_succ, Bool.and_eq_true, decide_eq_true_eq] at htbl
  exact ⟨htbl.1.1, htbl.1.2, htbl.2⟩

/-- Physical width-6 eastern strip code along trajectory `evol y t`. -/
def physStrip (y : Int → Bool) (t : Nat) : Nat :=
  packW (evol y t 0) (evol y t 1) (evol y t 2) (evol y t 3) (evol y t 4) (evol y t 5)

theorem physStrip_step_mem (y : Int → Bool) (t : Nat) :
    physStrip y t < 64 ∧
    stripMatchesSym (physStrip y t) (symOfPair (evol y t 0) (evol y t 1)) = true ∧
    (singleStripMask (symOfPair (evol y t 0) (evol y t 1)) (physStrip y t)).testBit
      (physStrip y (t + 1)) = true := by
  have h1 : evol y (t + 1) 1 = rule (evol y t 0) (evol y t 1) (evol y t 2) := rfl
  have h2 : evol y (t + 1) 2 = rule (evol y t 1) (evol y t 2) (evol y t 3) := rfl
  have h3 : evol y (t + 1) 3 = rule (evol y t 2) (evol y t 3) (evol y t 4) := rfl
  have h4 : evol y (t + 1) 4 = rule (evol y t 3) (evol y t 4) (evol y t 5) := rfl
  have h5 : evol y (t + 1) 5 = rule (evol y t 4) (evol y t 5) (evol y t 6) := rfl
  unfold physStrip
  rw [h1, h2, h3, h4, h5]
  exact packW_step_mem (evol y t 0) (evol y t 1) (evol y t 2) (evol y t 3) (evol y t 4) (evol y t 5) (evol y (t + 1) 0) (evol y t 6)

theorem umwelt_init_mask : umweltMask 0 = 18446744073709551615 := by decide

private def chkCoverSym (s sym : Nat) : Bool :=
  allPow2 (fun st =>
    if (umweltMask s).testBit st && stripMatchesSym st sym then
      match umweltStep s sym with
      | none => false
      | some t =>
        decide (t < umweltStateCount) &&
        decide ((singleStripMask sym st &&& umweltMask t) = singleStripMask sym st)
    else true) 6 0

private def chkCoverState (s : Nat) : Bool :=
  if s < umweltStateCount then
    chkCoverSym s 0 && chkCoverSym s 1 && chkCoverSym s 2 && chkCoverSym s 3
  else true

/-- Kernel-checked inductive union-mask closure of the minimized width-6 quotient cover. -/
theorem umwelt_cover_closed_sound :
    allPow2 chkCoverState 8 0 = true := by decide +kernel

private theorem umwelt_cover_step {q sym st : Nat} (hq : q < umweltStateCount)
    (hsym : sym < 4) (hst : st < 64)
    (hmem : (umweltMask q).testBit st = true)
    (hmatch : stripMatchesSym st sym = true) :
    ∃ q', umweltStep q sym = some q' ∧ q' < umweltStateCount ∧
      (singleStripMask sym st &&& umweltMask q') = singleStripMask sym st := by
  have hs := allPow2_spec chkCoverState 8 0 q
    (Nat.lt_trans hq (by decide)) umwelt_cover_closed_sound
  rw [Nat.zero_add] at hs
  unfold chkCoverState at hs
  simp only [hq, ↓reduceIte, Bool.and_eq_true] at hs
  have hchk : chkCoverSym q sym = true := by
    match sym, hsym with
    | 0, _ => exact hs.1.1.1
    | 1, _ => exact hs.1.1.2
    | 2, _ => exact hs.1.2
    | 3, _ => exact hs.2
  have hst_ok := allPow2_spec _ 6 0 st hst hchk
  rw [Nat.zero_add, hmem, hmatch] at hst_ok
  simp only [Bool.and_self, ↓reduceIte] at hst_ok
  cases hstep : umweltStep q sym with
  | none => rw [hstep] at hst_ok; cases hst_ok
  | some q' =>
    rw [hstep] at hst_ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hst_ok
    exact ⟨q', rfl, hst_ok.1, hst_ok.2⟩

theorem physStrip_cover_step (y : Int → Bool) (t q : Nat)
    (hq : q < umweltStateCount)
    (hmem : (umweltMask q).testBit (physStrip y t) = true) :
    ∃ q', umweltStep q (symOfPair (evol y t 0) (evol y t 1)) = some q' ∧
      q' < umweltStateCount ∧
      (umweltMask q').testBit (physStrip y (t + 1)) = true := by
  have ⟨hst_lt, hmatch, hnext⟩ := physStrip_step_mem y t
  have ⟨q', hstep, hq', hand⟩ :=
    umwelt_cover_step hq (symOfPair_lt _ _) hst_lt hmem hmatch
  have hb := congrArg (fun z => z.testBit (physStrip y (t + 1))) hand
  rw [Nat.testBit_and, hnext, Bool.true_and] at hb
  exact ⟨q', hstep, hq', hb⟩

/-- Sum of successor Perron weights out of state `s`. -/
def umweltOutWeight (s : Nat) : Nat :=
  (match umweltStep s 0 with | none => 0 | some t => umweltWeight t) +
  (match umweltStep s 1 with | none => 0 | some t => umweltWeight t) +
  (match umweltStep s 2 with | none => 0 | some t => umweltWeight t) +
  (match umweltStep s 3 with | none => 0 | some t => umweltWeight t)

private def chkPerronState (s : Nat) : Bool :=
  if s < umweltStateCount then
    decide (54433 ≤ umweltWeight s) &&
    decide (1000 * umweltOutWeight s ≤ 2347 * umweltWeight s)
  else true

/-- Kernel-checked integer Perron weight inequality certifying base `2347/1000`. -/
theorem umwelt_perron_weight_ok :
    allPow2 chkPerronState 8 0 = true := by decide +kernel

private def chkStepLtState (s : Nat) : Bool :=
  if s < umweltStateCount then
    (match umweltStep s 0 with | none => true | some t => decide (t < umweltStateCount)) &&
    (match umweltStep s 1 with | none => true | some t => decide (t < umweltStateCount)) &&
    (match umweltStep s 2 with | none => true | some t => decide (t < umweltStateCount)) &&
    (match umweltStep s 3 with | none => true | some t => decide (t < umweltStateCount))
  else true

/-- Kernel-checked target-state range check for every transition of `umweltStep`. -/
theorem umwelt_step_target_lt :
    allPow2 chkStepLtState 8 0 = true := by decide +kernel

/-- Count of length-`n` symbol words accepted by `umweltStep` starting at state `s`. -/
def umweltWordCount : Nat → Nat → Nat
  | 0, _ => 1
  | n + 1, s =>
    (match umweltStep s 0 with | none => 0 | some t => umweltWordCount n t) +
    (match umweltStep s 1 with | none => 0 | some t => umweltWordCount n t) +
    (match umweltStep s 2 with | none => 0 | some t => umweltWordCount n t) +
    (match umweltStep s 3 with | none => 0 | some t => umweltWordCount n t)

/-- Explicit list of length-`n` two-column words accepted by `umweltStep` from state `q`. -/
def umweltAcceptedWords : Nat → Nat → List (List (Bool × Bool))
  | 0, _ => [[]]
  | n + 1, q =>
    (match umweltStep q 0 with | none => [] | some t => (umweltAcceptedWords n t).map ((false, false) :: ·)) ++
    (match umweltStep q 1 with | none => [] | some t => (umweltAcceptedWords n t).map ((false, true) :: ·)) ++
    (match umweltStep q 2 with | none => [] | some t => (umweltAcceptedWords n t).map ((true, false) :: ·)) ++
    (match umweltStep q 3 with | none => [] | some t => (umweltAcceptedWords n t).map ((true, true) :: ·))

theorem umweltAcceptedWords_length : ∀ (n q : Nat),
    (umweltAcceptedWords n q).length = umweltWordCount n q
  | 0, _ => rfl
  | n + 1, q => by
    simp only [umweltAcceptedWords, umweltWordCount, List.length_append]
    have hlen (sym : Nat) (p : Bool × Bool) :
        (match umweltStep q sym with | none => [] | some t => (umweltAcceptedWords n t).map (p :: ·)).length =
        (match umweltStep q sym with | none => 0 | some t => umweltWordCount n t) := by
      cases umweltStep q sym with
      | none => rfl
      | some t => simp [umweltAcceptedWords_length n t]
    rw [hlen 0 (false, false), hlen 1 (false, true), hlen 2 (true, false), hlen 3 (true, true)]

private def twoColSeg0 (y : Int → Bool) : Nat → Nat → List (Bool × Bool)
  | _, 0 => []
  | t, k + 1 => (evol y t 0, evol y t 1) :: twoColSeg0 y (t + 1) k

private theorem map_range_add_seg0 {α : Type} (f : Nat → α) : ∀ (n t : Nat),
    (List.range n).map (fun k => f (t + k)) =
      match n with
      | 0 => []
      | k + 1 => f t :: (List.range k).map (fun j => f (t + 1 + j))
  | 0, _ => rfl
  | k + 1, t => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro j _
    show f (t + (j + 1)) = f (t + 1 + j)
    congr 1; omega

private theorem twoColWord_eq_seg0 (a : Int) (n : Nat) (x : Int → Bool) :
    twoColWord a n x = twoColSeg0 (fun q => x (q + a)) 0 n := by
  let y : Int → Bool := fun q => x (q + a)
  have step : ∀ (k t : Nat),
      (List.range k).map (fun j => (evol x (t + j) a, evol x (t + j) (a + 1))) =
        twoColSeg0 y t k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro t
      rw [map_range_add_seg0 (fun s => (evol x s a, evol x s (a + 1))) (k + 1) t]
      dsimp only [twoColSeg0]
      rw [← ih (t + 1)]
      congr 1
      have h1 := evol_shift x a t 0
      have h2 := evol_shift x a t 1
      rw [show (0 : Int) + a = a by omega] at h1
      rw [show (1 : Int) + a = a + 1 by omega] at h2
      exact Prod.ext h1.symm h2.symm
  simpa [twoColWord] using step n 0

private theorem twoColSeg0_mem_aux (y : Int → Bool) : ∀ (n t q : Nat),
    q < umweltStateCount →
    (umweltMask q).testBit (physStrip y t) = true →
    twoColSeg0 y t n ∈ umweltAcceptedWords n q
  | 0, _, _, _, _ => by simp [twoColSeg0, umweltAcceptedWords]
  | n + 1, t, q, hq, hmem => by
    have ⟨q', hstep, hq', hmem'⟩ := physStrip_cover_step y t q hq hmem
    have ih := twoColSeg0_mem_aux y n (t + 1) q' hq' hmem'
    dsimp only [twoColSeg0, umweltAcceptedWords]
    cases hb0 : evol y t 0 <;> cases hb1 : evol y t 1 <;>
      simp [hb0, hb1, symOfPair] at hstep ⊢ <;>
      simp [hstep, ih]

/-- Every realized length-`n` Rule 30 two-column word is accepted from quotient state `0`. -/
theorem twoColWord_mem_umwelt (a : Int) (n : Nat) (x : Int → Bool) :
    twoColWord a n x ∈ umweltAcceptedWords n 0 := by
  rw [twoColWord_eq_seg0]
  apply twoColSeg0_mem_aux _ n 0 0 (by decide)
  rw [umwelt_init_mask, show (18446744073709551615 : Nat) = 2 ^ 64 - 1 by decide,
    Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (physStrip_step_mem _ 0).1

/-- End-to-end physical bound: `twoColCount a n` is bounded by `umweltWordCount n 0`. -/
theorem umwelt_twoColCount_le_wordCount (a : Int) (n : Nat) :
    twoColCount a n ≤ umweltWordCount n 0 := by
  rw [← umweltAcceptedWords_length n 0]
  exact twoColCount_le_cover (twoColWord_mem_umwelt a n)

/-- All-`n` weighted growth bound for the minimized quotient cover automaton. -/
theorem umwelt_cover_growth_bound_all_n :
    ∀ n s, s < umweltStateCount →
      1000 ^ n * 54433 * umweltWordCount n s ≤ 2347 ^ n * umweltWeight s := by
  intro n
  induction n with
  | zero =>
    intro s hs
    have hp := allPow2_spec chkPerronState 8 0 s
      (Nat.lt_trans hs (by decide)) umwelt_perron_weight_ok
    rw [Nat.zero_add] at hp
    unfold chkPerronState at hp
    simp only [hs, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hp
    simp only [umweltWordCount, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
    exact hp.1
  | succ n ih =>
    intro s hs
    have hw := allPow2_spec chkPerronState 8 0 s
      (Nat.lt_trans hs (by decide)) umwelt_perron_weight_ok
    rw [Nat.zero_add] at hw
    unfold chkPerronState at hw
    simp only [hs, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hw
    have hstep_ineq : 1000 * umweltOutWeight s ≤ 2347 * umweltWeight s := hw.2
    unfold umweltOutWeight at hstep_ineq
    have hlt_all := allPow2_spec chkStepLtState 8 0 s
      (Nat.lt_trans hs (by decide)) umwelt_step_target_lt
    rw [Nat.zero_add] at hlt_all
    unfold chkStepLtState at hlt_all
    simp only [hs, ↓reduceIte, Bool.and_eq_true] at hlt_all
    have hbound_sym : ∀ (sym : Nat),
        (match umweltStep s sym with | none => true | some t => decide (t < umweltStateCount)) = true →
        1000 ^ n * 54433 * (match umweltStep s sym with | none => 0 | some t => umweltWordCount n t) ≤
        2347 ^ n * (match umweltStep s sym with | none => 0 | some t => umweltWeight t) := by
      intro sym hsym
      cases hst : umweltStep s sym with
      | none => simp
      | some t =>
        rw [hst, decide_eq_true_eq] at hsym
        exact ih t hsym
    have h0 := hbound_sym 0 hlt_all.1.1.1
    have h1 := hbound_sym 1 hlt_all.1.1.2
    have h2 := hbound_sym 2 hlt_all.1.2
    have h3 := hbound_sym 3 hlt_all.2
    calc 1000 ^ (n + 1) * 54433 * umweltWordCount (n + 1) s
        = 1000 * (1000 ^ n * 54433 * (match umweltStep s 0 with | none => 0 | some t => umweltWordCount n t) +
                 1000 ^ n * 54433 * (match umweltStep s 1 with | none => 0 | some t => umweltWordCount n t) +
                 1000 ^ n * 54433 * (match umweltStep s 2 with | none => 0 | some t => umweltWordCount n t) +
                 1000 ^ n * 54433 * (match umweltStep s 3 with | none => 0 | some t => umweltWordCount n t)) := by
            simp only [umweltWordCount, Nat.pow_succ, Nat.mul_add]
            ac_rfl
      _ ≤ 1000 * (2347 ^ n * (match umweltStep s 0 with | none => 0 | some t => umweltWeight t) +
                 2347 ^ n * (match umweltStep s 1 with | none => 0 | some t => umweltWeight t) +
                 2347 ^ n * (match umweltStep s 2 with | none => 0 | some t => umweltWeight t) +
                 2347 ^ n * (match umweltStep s 3 with | none => 0 | some t => umweltWeight t)) := by
            exact Nat.mul_le_mul_left 1000 (by omega)
      _ = 2347 ^ n * (1000 * ((match umweltStep s 0 with | none => 0 | some t => umweltWeight t) +
                 (match umweltStep s 1 with | none => 0 | some t => umweltWeight t) +
                 (match umweltStep s 2 with | none => 0 | some t => umweltWeight t) +
                 (match umweltStep s 3 with | none => 0 | some t => umweltWeight t))) := by
            simp only [← Nat.mul_add]
            rw [Nat.mul_left_comm]
      _ ≤ 2347 ^ n * (2347 * umweltWeight s) := Nat.mul_le_mul_left _ hstep_ineq
      _ = 2347 ^ (n + 1) * umweltWeight s := by
            rw [Nat.pow_succ, Nat.mul_assoc]

/-- End-to-end physical Rule 30 two-column growth bound from the blind quotient cover. -/
theorem umwelt_twoColCount_mul_le (a : Int) (n : Nat) :
    1000 ^ n * twoColCount a n ≤ 19 * 2347 ^ n := by
  have hcov : twoColCount a n ≤ umweltWordCount n 0 := umwelt_twoColCount_le_wordCount a n
  have hw := umwelt_cover_growth_bound_all_n n 0 (by decide)
  have hw0 : umweltWeight 0 = 1000000 := by decide
  rw [hw0] at hw
  have hc : 1000000 ≤ 54433 * 19 := by decide
  have hscaled : 54433 * (1000 ^ n * twoColCount a n) ≤ 54433 * (19 * 2347 ^ n) :=
    calc 54433 * (1000 ^ n * twoColCount a n)
        ≤ 54433 * (1000 ^ n * umweltWordCount n 0) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcov)
      _ = 1000 ^ n * 54433 * umweltWordCount n 0 := by ac_rfl
      _ ≤ 2347 ^ n * 1000000 := hw
      _ ≤ 2347 ^ n * (54433 * 19) := Nat.mul_le_mul_left _ hc
      _ = 54433 * (19 * 2347 ^ n) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left hscaled (by decide : 0 < 54433)

set_option exponentiation.threshold 2048 in
private theorem umwelt_pow_lt_hedlund : ∀ m : Nat, 10 ≤ m →
    19 * 2347 ^ (m + 1) < 4 * 1000 * 3000 ^ m
  | 0, hm => absurd hm (by decide)
  | m + 1, hm => by
    by_cases hbase : m + 1 = 10
    · rw [hbase]; decide
    · have ih := umwelt_pow_lt_hedlund m (by omega)
      calc 19 * 2347 ^ (m + 1 + 1)
          = 2347 * (19 * 2347 ^ (m + 1)) := by rw [Nat.pow_succ]; ac_rfl
        _ < 2347 * (4 * 1000 * 3000 ^ m) := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ ≤ 3000 * (4 * 1000 * 3000 ^ m) := Nat.mul_le_mul_right _ (by decide)
        _ = 4 * 1000 * 3000 ^ (m + 1) := by rw [Nat.pow_succ]; ac_rfl

/-- Strict improvement over Hedlund's `4 * 3 ^ m` two-column bound for all `m ≥ 10`. -/
theorem umwelt_twoColCount_lt_hedlund (a : Int) {m : Nat} (hm : 10 ≤ m) :
    twoColCount a (m + 1) < 4 * 3 ^ m := by
  have h1 := umwelt_twoColCount_mul_le a (m + 1)
  have h2 := umwelt_pow_lt_hedlund m hm
  have hrhs : 4 * 1000 * 3000 ^ m = 1000 ^ (m + 1) * (4 * 3 ^ m) := by
    rw [show (3000 : Nat) = 1000 * 3 by decide, Nat.mul_pow, Nat.pow_succ]
    ac_rfl
  rw [hrhs] at h2
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt h1 h2)

/-! ## 2. Rival-verified valve-clearing family bridged to `Rule30ApexModels.even_zero_cleared_bounds` -/

/-- Exact Boolean checker for `Rule30ApexModels.InG0` via the light-cone derivative. -/
def inG0Bool (w : List Bool) : Bool :=
  xor (apex (w ++ [false])) (apex (w ++ [true]))

theorem inG0_of_inG0Bool {w : List Bool} (h : inG0Bool w = true) : InG0 w := by
  unfold InG0 delta
  exact h

/-- Canonical even-white prefix of length `2 * k` encoding odd bits from `c`. -/
def evenZeroPref : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, c => false :: c.testBit 0 :: evenZeroPref k (c / 2)

private theorem length_evenZeroPref : ∀ (k c : Nat), (evenZeroPref k c).length = 2 * k
  | 0, _ => rfl
  | k + 1, c => by
    simp only [evenZeroPref, List.length_cons]
    have ih := length_evenZeroPref k (c / 2)
    omega

private theorem evenZeroPref_evenWhite : ∀ (k c j : Nat), j < k →
    (evenZeroPref k c).getD (2 * j) false = false
  | 0, _, _, hj => by omega
  | k + 1, c, 0, _ => rfl
  | k + 1, c, j + 1, hj => by
    have ih := evenZeroPref_evenWhite k (c / 2) j (by omega)
    simpa [evenZeroPref, show 2 * (j + 1) = 2 * j + 1 + 1 by omega] using ih

private theorem evenZeroPref_inj : ∀ (k a b : Nat),
    a < 2 ^ k → b < 2 ^ k → evenZeroPref k a = evenZeroPref k b → a = b
  | 0, a, b, ha, hb, _ => by omega
  | k + 1, a, b, ha, hb, heq => by
    simp only [evenZeroPref, List.cons.injEq, true_and] at heq
    have hbit : a.testBit 0 = b.testBit 0 := heq.1
    have hrest : a / 2 = b / 2 :=
      evenZeroPref_inj k (a / 2) (b / 2)
        (by rw [Nat.pow_succ] at ha; omega) (by rw [Nat.pow_succ] at hb; omega) heq.2
    have hmod : a % 2 = b % 2 := by
      have ha0 : a.testBit 0 = decide (a % 2 = 1) := by rw [Nat.testBit_zero]
      have hb0 : b.testBit 0 = decide (b % 2 = 1) := by rw [Nat.testBit_zero]
      rw [ha0, hb0] at hbit
      cases Nat.mod_two_eq_zero_or_one a <;> cases Nat.mod_two_eq_zero_or_one b <;> simp_all
    omega

/-- Binary lookup tree storing the 128 CEGAR-discovered clearing suffixes. -/
private def sTree : BTree (List Bool) :=
  (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf [false, false]) (BTree.leaf [true, true, false, true, false, false, false, false, false, true, true, true, true, true, true, false])) (BTree.node (BTree.leaf [true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false]) (BTree.leaf [false, true, false, false, true, true, false, true, true, false, true, false, false, false]))) (BTree.node (BTree.node (BTree.leaf [false, true, true, true, true, true, false, false, true, false, false, true, true, false]) (BTree.leaf [false, true, false, false, true, false, false, true, false, false, true, false, false, true, true, false])) (BTree.node (BTree.leaf [false, false, false, true, false, false, true, true, false, true, true, false, true, false, false, false]) (BTree.leaf [true, false, false, false, true, false, false, true, true, true, true, true, true, true, true, false, true, false, false, false])))) (BTree.node (BTree.node (BTree.node (BTree.leaf [true, true, false, false, true, false, false, false, true, false, false, false, false, false, false, false]) (BTree.leaf [true, true, true, true, true, true, false, false, true, false, false, true, true, false])) (BTree.node (BTree.leaf [true, true, false, true, true, true, false, true, false, false, false, false, false, false, false, true, false, false, true, false, false, false]) (BTree.leaf [true, false, false, false, true, true, false, true, true, true, true, false]))) (BTree.node (BTree.node (BTree.leaf [false, true, false, false, true, false, false, false]) (BTree.leaf [false, true, false, true, true, false, true, false, false, false, false, false, false, false])) (BTree.node (BTree.leaf [false, false, true, false, false, false, true, false, false, true, true, true, true, true, true, true, true, false, true, false, false, false]) (BTree.leaf [true, false, false, true, false, true, true, false, true, true, false, true, true, false, true, false, false, false]))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf [false, true, false, false, true, true, true, false, true, true, false, true, true, false, true, true, false, true, true, true, true, false]) (BTree.leaf [false, true, true, true, true, true, true, true, true, true, true, false])) (BTree.node (BTree.leaf [false, true, false, false, true, false, false, true, false, true, true, true, true, false]) (BTree.leaf [true, false, false, false, true, true, true, false, true, false, false, false, false, false, false, false]))) (BTree.node (BTree.node (BTree.leaf [true, false, false, false, true, false, false, false, false, false, false, true, true, false]) (BTree.leaf [false, true, true, false, true, false, false, true, false, true, true, true, true, false])) (BTree.node (BTree.leaf [true, false, false, false, false, false, false, true, true, false]) (BTree.leaf [false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false])))) (BTree.node (BTree.node (BTree.node (BTree.leaf [false, false, false, true, false, false, true, false, false, false]) (BTree.leaf [false, true, true, true, true, true, true, false])) (BTree.node (BTree.leaf [false, true, false, false, true, false, false, false, false, true, false, false, true, false, false, false]) (BTree.leaf [false, false, false, true, false, true, true, false, true, false, false, false, false, false, false, false]))) (BTree.node (BTree.node (BTree.leaf [true, true, false, true, true, false, true, false, false, false, false, false, false, false]) (BTree.leaf [true, true, true, false, true, true, true, false, true, false, false, true, false, true, true, true, true, false])) (BTree.node (BTree.leaf [true, true, true, false, true, false, false, false, false, false, false, false]) (BTree.leaf [true, false, true, false, false, false, true, false, false, false, false, false, false, false])))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf [true, true, false, true, true, false, true, false, false, false]) (BTree.leaf [true, false, false, true, false, false, true, false, false, true, true, false])) (BTree.node (BTree.leaf [true, false, false, false, false, false, false, false, true, true, false, true, true, true, true, false]) (BTree.leaf [true, false, false, false]))) (BTree.node (BTree.node (BTree.leaf [true, false, false, true, false, true, true, true, true, false]) (BTree.leaf [true, false, false, false, false, false, false, false, false, false, false, false])) (BTree.node (BTree.leaf [true, false, false, false, false, true, false, false, true, false, false, false]) (BTree.leaf [false, false, false, true, false, false, true, true, false, true, false, false, false, true, false, true, true, true, true, false])))) (BTree.node (BTree.node (BTree.node (BTree.leaf [false, true, true, true, true, true, true, false, false, true, true, true, true, true, true, false]) (BTree.leaf [false, false, true, false, false, false, true, false, false, false, false, false, false, true, true, false])) (BTree.node (BTree.leaf [true, false, false, true, true, true, true, true, true, true, true, true, true, false]) (BTree.leaf [true, false, false, true, true, false]))) (BTree.node (BTree.node (BTree.leaf [false, true, false, false, true, false, false, true, true, false]) (BTree.leaf [true, false, false, true, false, false, true, false, false, false])) (BTree.node (BTree.leaf [false, true, false, false, true, false, false, false, true, false, false, false, false, false, false, false]) (BTree.leaf [true, true, false, true, true, false, true, true, false, true, true, true, true, false]))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf [true, true, false, false, true, false, false, false, false, false, false, false, false, false, false, true, true, false]) (BTree.leaf [false, false, false, false, false, true, false, false, true, false, false, false])) (BTree.node (BTree.leaf [false, false, false, true, true, true, true, true, true, false]) (BTree.leaf [true, true, false, true, true, true, false, false, true, true, false, true, true, false, true, false, false, false]))) (BTree.node (BTree.node (BTree.leaf [true, false, false, false, false, false, false, false, false, false, false, true, true, false]) (BTree.leaf [false, false, false, true, false, false, true, false, false, false, false, true, false, false, true, false, false, false])) (BTree.node (BTree.leaf [false, true, false, true, true, true, true, false]) (BTree.leaf [false, true, false, false, false, true, true, true, false, false, false, true, false, false, true, false, false, true, true, false])))) (BTree.node (BTree.node (BTree.node (BTree.leaf [true, true, true, false, true, true, false, false, false, false, false, true, true, true, true, true, true, false]) (BTree.leaf [true, false, false, true, true, false, false, true, true, true, true, true, true, false])) (BTree.node (BTree.leaf [true, true, true, false, true, false, false, true, false, true, true, true, true, false]) (BTree.leaf [false, false, true, true, true, false, true, true, true, false, true, false, false, true, false, true, true, true, true, false]))) (BTree.node (BTree.node (BTree.leaf [true, false, false, false, false, true, false, false, true, true, false, true, true, false, true, false, false, false]) (BTree.leaf [false, false, true, true, true, false, true, false, false, false, false, false, false, false])) (BTree.node (BTree.leaf [false, false, true, false, true, false, false, false, true, false, false, false, false, false, false, false]) (BTree.leaf [false, true, false, false, true, true, false, true, true, false, true, true, false, true, true, true, true, false]))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf [true, false]) (BTree.leaf [false, false, true, true, false, true, true, false, true, false, false, false])) (BTree.node (BTree.leaf [true, true, true, true, false, false, true, false, false, true, true, false]) (BTree.leaf [false, true, false, false, true, true, false, false, true, false, false, false, false, false, false, false, false, false, false, true, true, false]))) (BTree.node (BTree.node (BTree.leaf [true, true, true, true, true, true, true, true, true, true, true, true, true, false]) (BTree.leaf [false, false, false, false, false, true, true, true, false, false, false, true, false, true, false, true, true, false, true, false, false, false])) (BTree.node (BTree.leaf [false, false, true, false, false, false]) (BTree.leaf [true, true, false, true, false, false, false, true, false, true, false, true, true, false, true, false, false, false])))) (BTree.node (BTree.node (BTree.node (BTree.leaf [true, true, true, true, true, true, true, true, true, false]) (BTree.leaf [false, false, true, false, false, true, false, true, true, true, true, false])) (BTree.node (BTree.leaf [true, false, true, false, false, true, false, true, true, true, true, false]) (BTree.leaf [false, false, true, false, false, false, false, false, false, false, false, false, false, false]))) (BTree.node (BTree.node (BTree.leaf [true, true, true, true, true, false]) (BTree.leaf [false, false, true, false, false, false, false, true, false, false, true, false, false, false])) (BTree.node (BTree.leaf [false, false, false, false, false, true, false, false, true, true, false, true, false, false, false, true, false, true, true, true, true, false]) (BTree.leaf [true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, false]))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf [false, false, true, false, false, true, false, false, true, false, false, true, false, true, true, true, true, false]) (BTree.leaf [false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, true, true, false])) (BTree.node (BTree.leaf [false, false, true, true, false, true, false, true, true, true, false, false, true, true, false, true, true, false, true, false, false, false]) (BTree.leaf [false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, true, true, false]))) (BTree.node (BTree.node (BTree.leaf [true, true, true, true, true, false, false, true, true, true, true, true, true, false]) (BTree.leaf [false, false, true, false, false, true, true, true, true, true, true, true, true, true, true, false])) (BTree.node (BTree.leaf [false, false, true, false, false, true, true, false]) (BTree.leaf [false, false, true, false, false, false, true, false, false, false, false, false, false, false])))) (BTree.node (BTree.node (BTree.node (BTree.leaf [false, false, true, false, false, true, true, true, false, false, true, false, false, true, true, false]) (BTree.leaf [false, false, false, true, false, false, true, false, false, true, true, false])) (BTree.node (BTree.leaf [false, true, true, true, true, true, false, false, false, true, false, true, false, true, true, false, true, false, false, false]) (BTree.leaf [false, true, true, true, true, false]))) (BTree.node (BTree.node (BTree.leaf [false, true, true, false, true, true, true, false, true, false, false, true, false, true, true, true, true, false]) (BTree.leaf [false, false, false, true, false, false, true, false, false, false, true, false, false, false, false, false, false, false])) (BTree.node (BTree.leaf [false, true, true, true, true, false, true, true, false, true, true, true, true, false]) (BTree.leaf [false, false, true, true, false, true, true, false, true, true, false, true, true, true, true, false])))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf [true, false, true, true, false, true, true, true, false, false, true, false, false, true, false, false, true, false, false, false]) (BTree.leaf [false, false, true, true, false, false, true, false, false, false, false, false, false, false, false, false, false, true, true, false])) (BTree.node (BTree.leaf [false, false, false, true, false, false, true, false, false, true, true, true, false, false, true, false, false, true, true, false]) (BTree.leaf [true, false, true, false, false, false, false, false, false, false]))) (BTree.node (BTree.node (BTree.leaf [false, false, false, false, false, true, true, true, true, true, true, false]) (BTree.leaf [false, false, false, true, false, false, false, true, false, false, true, false, false, true, true, false])) (BTree.node (BTree.leaf [true, true, true, false, false, true, false, false, true, true, false, true, true, false, true, false, false, false]) (BTree.leaf [false, false, true, true, false, true, true, true, false, false, true, true, false, true, true, false, true, false, false, false])))) (BTree.node (BTree.node (BTree.node (BTree.leaf [false, false, true, false, false, false, false, false, false, false, false, false, false, true, true, false]) (BTree.leaf [true, true, true, false, false, true, false, true, false, true, true, false, true, false, false, false])) (BTree.node (BTree.leaf [false, false, true, false, false, true, true, true, true, true, false, true, false, true, true, false, true, false, false, false]) (BTree.leaf [false, true, true, true, false, true, true, true, true, true, true, false, true, false, false, false]))) (BTree.node (BTree.node (BTree.leaf [false, false, false, false, false, false, false, true, false, true, true, false, true, false, false, false, false, false, false, false]) (BTree.leaf [true, true, true, false])) (BTree.node (BTree.leaf [true, false, true, true, true, false, true, false, false, true, false, true, true, true, true, false]) (BTree.leaf [true, true, true, false, true, true, false, true, true, true, true, false]))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf [true, true, false, false, true, true, true, false, true, false, false, true, false, true, true, true, true, false]) (BTree.leaf [true, true, true, false, false, true, true, true, true, true, true, false])) (BTree.node (BTree.leaf [true, false, true, true, false, true, true, true, true, false]) (BTree.leaf [false, false, false, false, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, false, false, false]))) (BTree.node (BTree.node (BTree.leaf [false, false, false, false, true, true, false, false, false, false, true, true, false, true, true, false, true, false, false, false, false, false, false, false]) (BTree.leaf [true, true, false, true, true, true, true, true, true, false, true, false, false, false])) (BTree.node (BTree.leaf [true, false, true, false, false, false]) (BTree.leaf [false, true, true, true, false, false, true, true, false, true, true, false, true, false, false, false])))) (BTree.node (BTree.node (BTree.node (BTree.leaf [false, false, true, false, false, false, false, true, false, false, true, true, false, true, true, false, true, false, false, false]) (BTree.leaf [true, true, false, true, false, true, true, false, true, false, false, false])) (BTree.node (BTree.leaf [false, false, false, false, true, true, true, false, true, false, false, false, false, false, false, false]) (BTree.leaf [true, true, false, false, true, true, false, true, true, false, true, false, false, false]))) (BTree.node (BTree.node (BTree.leaf [false, false, true, false, true, false, false, false, false, true, true, true, true, true, true, true, true, true, true, false]) (BTree.leaf [true, true, false, false, true, false, false, true, false, false, true, false, false, false])) (BTree.node (BTree.leaf [false, false, false, true, false, false, true, true, false, true, true, false, true, true, false, true, true, true, true, false]) (BTree.leaf [false, false, false, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, false]))))))))

/-- CEGAR-discovered even-zero prefixes of length `14`. -/
def umweltL (i : Fin 128) : List Bool := evenZeroPref 7 i.val

/-- CEGAR-discovered clearing suffixes of even length at most `24`. -/
def umweltS (i : Fin 128) : List Bool := BTree.lookup [] 7 sTree i.val

theorem umwelt_lenL : ∀ i : Fin 128, (umweltL i).length = 2 * 7 :=
  fun i => length_evenZeroPref 7 i.val

theorem umwelt_injL : ∀ i j : Fin 128, umweltL i = umweltL j → i = j := by
  intro i j h
  exact Fin.ext (evenZeroPref_inj 7 i.val j.val i.isLt j.isLt h)

theorem umwelt_evenWhite (i : Fin 128) (k : Nat) (hk : k < 7) :
    (umweltL i).getD (2 * k) false = false :=
  evenZeroPref_evenWhite 7 i.val k hk

private def chkValvePair (idx : Nat) : Bool :=
  let s := BTree.lookup [] 7 sTree idx
  decide (s.length % 2 = 0) && decide (s.length ≤ 2 * 12) &&
    inG0Bool (evenZeroPref 7 idx ++ s)

private theorem umwelt_valve_all_ok : allPow2 chkValvePair 7 0 = true := by
  decide +kernel

theorem umwelt_evenS (j : Fin 128) : (umweltS j).length % 2 = 0 := by
  have h := allPow2_spec chkValvePair 7 0 j.val j.isLt umwelt_valve_all_ok
  rw [Nat.zero_add] at h
  unfold chkValvePair at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem umwelt_bndS (j : Fin 128) : (umweltS j).length ≤ 2 * 12 := by
  have h := allPow2_spec chkValvePair 7 0 j.val j.isLt umwelt_valve_all_ok
  rw [Nat.zero_add] at h
  unfold chkValvePair at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem umwelt_cleared_inG0 (i : Fin 128) : InG0 (umweltL i ++ umweltS i) := by
  have h := allPow2_spec chkValvePair 7 0 i.val i.isLt umwelt_valve_all_ok
  rw [Nat.zero_add] at h
  unfold chkValvePair at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact inG0_of_inG0Bool h.2

/-- Full instantiation of all 8 conclusions of `Rule30ApexModels.even_zero_cleared_bounds`
for the CEGAR-discovered `128`-prefix family at horizon `N = 7 + 12`. -/
theorem umwelt_cleared_bounds :
    let F := evenZeroClearedFamily umweltL umweltS umwelt_lenL umwelt_injL
      umwelt_evenWhite umwelt_evenS umwelt_bndS umwelt_cleared_inG0
    (∀ i j : Fin 128, delta (umweltL i ++ umweltS j) = decide (i = j)) ∧
    (∀ S1 S0 (N1 : NFA S1) (N0 : NFA S0),
      N1.RecognizesUpTo true (7 + 12) → N0.RecognizesUpTo false (7 + 12) → 128 ≤ S1 * S0) ∧
    (∀ St (A : NFA St), A.RecognizesUpTo true (7 + 12) → 128 ≤ St * (St + 1)) ∧
    (∀ St (A : XorNFA St), A.CorrectUpTo (7 + 12) → 128 ≤ St) ∧
    (∀ St (U : UFA St (7 + 12)), U.toNFA.RecognizesUpTo true (7 + 12) → 128 ≤ St) ∧
    (∀ St (A : DFA St), A.CorrectUpTo (7 + 12) → 128 ≤ St) ∧
    (∀ (T : CommTree (Fin 128) (Fin 128 × Bool)),
      (∀ i j,
        T.eval i (j, false) = apex (F.L i ++ F.R0 j) ∧
        T.eval i (j, true) = apex (F.L i ++ F.R1 j)) →
      128 ≤ T.leaves ∧ 128 ≤ 2 ^ T.depth) ∧
    (1 ≤ 7 → ∀ St c fuel (A : TwoWayDFA St),
      (∀ i j,
        A.runCut (2 * 7) (F.L i ++ F.R0 j) fuel A.start 1 c = some (apex (F.L i ++ F.R0 j)) ∧
        A.runCut (2 * 7) (F.L i ++ F.R1 j) fuel A.start 1 c = some (apex (F.L i ++ F.R1 j))) →
      128 ≤ 2 * (St + 1) ^ c) :=
  even_zero_cleared_bounds umweltL umweltS umwelt_lenL umwelt_injL
    umwelt_evenWhite umwelt_evenS umwelt_bndS umwelt_cleared_inG0

#print axioms umwelt_cover_closed_sound
#print axioms umwelt_perron_weight_ok
#print axioms umwelt_twoColCount_mul_le
#print axioms umwelt_twoColCount_lt_hedlund
#print axioms umwelt_cleared_inG0
#print axioms umwelt_cleared_bounds

end Rule30UmweltCertified
