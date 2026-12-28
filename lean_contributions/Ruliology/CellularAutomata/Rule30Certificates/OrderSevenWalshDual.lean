module

public import Ruliology.CellularAutomata.Rule30Certificates.OrderSixWalsh

/-!
# Spectral dual certificates for order-7 sharp width and orders 2 through 5 interior offsets

Encodes exact spectral-space Farkas-Parseval dual witnesses proving that no nonzero-scale
one-step coboundary of potential width `m ≤ 12` cancels all Walsh coefficients below order `7`
(`specDual7` for site `0` at offset `s0 = 0`, and `specDual7West` for the west-shifted window
at `s0 = -1`), together with seventeen interior spectral duals covering all remaining non-edge
offsets for orders `2` through `5` at `m = 2 * d - 2`.

Order-7 witnesses are checked through unsigned bit-packed lane-parallel Walsh-Hadamard and
adjoint operators (`dFwhtPacked`, `adjPullPacked`, and `adjPadPacked`).
`Rule30OrderSevenWalshDual` proves soundness of these operators and connects the certificates to
arbitrary-offset and sharp-width impossibility theorems.
-/

@[expose] public section

set_option Elab.async false
set_option autoImplicit false

namespace Ruliology.CellularAutomata.Rule30OrderSevenWalshDual

open Rule30Jen Rule30OneStepWalshBarriers Rule30OrderSixWalsh

/-- Read the all-white (weight-0) leaf of a `Vec w` tree. -/
def zeroMaskLeaf : {w : Nat} → Vec w → Int
  | 0, .leaf v => v
  | _ + 1, .node l _ => zeroMaskLeaf l

/-- Read the single-bit mask leaf at position `idx` of a `Vec w` tree. -/
def unitMaskLeaf : {w : Nat} → Vec w → Nat → Int
  | 0, .leaf v, _ => v
  | _ + 1, .node _ r, 0 => zeroMaskLeaf r
  | _ + 1, .node l _, idx + 1 => unitMaskLeaf l idx

/-- Scaled spin at position `idx` represented on a `Vec w` tree. -/
def spinIdxVec (S : Int) : (w : Nat) → Nat → Vec w
  | 0, _ => .leaf S
  | w + 1, 0 => .node (constVec w S) (constVec w (-S))
  | w + 1, idx + 1 => padLeft (spinIdxVec S w idx)

/-- Check that `spec` is a valid spectral dual for order `d`, width `m`, and spin index `idx0`. -/
def checkSmallSpecDual (d m idx0 : Nat) (spec : Vec (m + 2)) : Bool :=
  allHighZero d spec && (unitMaskLeaf spec idx0 != 0) &&
    isZeroVec (Vec.sub (adjPullStep (Vec.fwht spec)) (adjPad (Vec.fwht spec)))

/-- Bit width per lane for packed order-7 FWHT and adjoint checks. -/
def dLaneBits : Nat := 128

/-- Lane modulus base `2 ^ dLaneBits`. -/
def dMod0 : Nat := let m64 := 4294967296 * 4294967296; m64 * m64

def dRep0 : Nat := 1
def dRep1 : Nat := dRep0 + (dRep0 <<< 128)
def dRep2 : Nat := dRep1 + (dRep1 <<< 256)
def dRep3 : Nat := dRep2 + (dRep2 <<< 512)
def dRep4 : Nat := dRep3 + (dRep3 <<< 1024)
def dRep5 : Nat := dRep4 + (dRep4 <<< 2048)
def dRep6 : Nat := dRep5 + (dRep5 <<< 4096)
def dRep7 : Nat := dRep6 + (dRep6 <<< 8192)
def dRep8 : Nat := dRep7 + (dRep7 <<< 16384)
def dRep9 : Nat := dRep8 + (dRep8 <<< 32768)
def dRep10 : Nat := dRep9 + (dRep9 <<< 65536)
def dRep11 : Nat := dRep10 + (dRep10 <<< 131072)
def dRep12 : Nat := dRep11 + (dRep11 <<< 262144)
def dRep13 : Nat := dRep12 + (dRep12 <<< 524288)

def dRepAt : Nat → Nat
  | 0 => dRep0
  | 1 => dRep1
  | 2 => dRep2
  | 3 => dRep3
  | 4 => dRep4
  | 5 => dRep5
  | 6 => dRep6
  | 7 => dRep7
  | 8 => dRep8
  | 9 => dRep9
  | 10 => dRep10
  | 11 => dRep11
  | 12 => dRep12
  | _ => dRep13

/-- Packed lane-parallel fast Walsh-Hadamard transform with leaf bias `B`. -/
def dFwhtPacked (B : Nat) : {w : Nat} → Vec w → Nat
  | 0, .leaf z => (z + (B : Int)).toNat
  | w + 1, .node l r =>
    let fl := dFwhtPacked B l
    let fr := dFwhtPacked B r
    let bw2 := (2 * B) <<< w
    let shift := dLaneBits * (1 <<< w)
    (fl + fr) + (((fl + bw2 * dRepAt w) - fr) <<< shift)

/-- Packed lane-parallel adjoint of `padRight`. -/
def adjPadRightPacked (lb : Nat) : (w : Nat) → Nat → Nat
  | 0, v => (v % (1 <<< lb)) + (v >>> lb)
  | w + 1, v =>
    let sh := lb * (1 <<< (w + 1))
    let shOut := lb * (1 <<< w)
    adjPadRightPacked lb w (v % (1 <<< sh)) + (adjPadRightPacked lb w (v >>> sh) <<< shOut)

/-- Packed lane-parallel adjoint of `fun psi => padLeft (padRight psi)`. -/
def adjPadPacked (lb m : Nat) (v : Nat) : Nat :=
  let sh := lb * (1 <<< (m + 1))
  adjPadRightPacked lb m ((v % (1 <<< sh)) + (v >>> sh))

/-- Packed lane-parallel adjoint of `pullStepAux`. -/
def adjPullStepAuxPacked (lb : Nat) : (m : Nat) → Nat → Bool → Bool → Nat
  | 0, v, _, _ => v
  | m + 1, v, a, b =>
    let sh := lb * (1 <<< m)
    let c0 := adjPullStepAuxPacked lb m (v % (1 <<< sh)) b false
    let c1 := adjPullStepAuxPacked lb m (v >>> sh) b true
    let leftAcc :=
      match rule a b false, rule a b true with
      | false, false => c0 + c1
      | false, true => c0
      | true, false => c1
      | true, true => 0
    let rightAcc :=
      match rule a b false, rule a b true with
      | true, true => c0 + c1
      | true, false => c0
      | false, true => c1
      | false, false => 0
    leftAcc + (rightAcc <<< sh)

/-- Packed lane-parallel adjoint of `pullStep`. -/
def adjPullPacked (lb m : Nat) (v : Nat) : Nat :=
  let sh1 := lb * (1 <<< (m + 1))
  let sh0 := lb * (1 <<< m)
  let lv := v % (1 <<< sh1)
  let rv := v >>> sh1
  let u00 := lv % (1 <<< sh0)
  let u01 := lv >>> sh0
  let u10 := rv % (1 <<< sh0)
  let u11 := rv >>> sh0
  (adjPullStepAuxPacked lb m u00 false false + adjPullStepAuxPacked lb m u01 false true) +
    (adjPullStepAuxPacked lb m u10 true false + adjPullStepAuxPacked lb m u11 true true)

def sdZero0 : Vec 0 := .leaf 0
def sdZero1 : Vec 1 := .node sdZero0 sdZero0
def sdZero2 : Vec 2 := .node sdZero1 sdZero1
def sdZero3 : Vec 3 := .node sdZero2 sdZero2
def sdZero4 : Vec 4 := .node sdZero3 sdZero3
def sdZero5 : Vec 5 := .node sdZero4 sdZero4
def sdZero6 : Vec 6 := .node sdZero5 sdZero5
def sdZero7 : Vec 7 := .node sdZero6 sdZero6
def sdZero8 : Vec 8 := .node sdZero7 sdZero7

/-- Power-of-two lane bound for `specDual7`. -/
def B7 : Nat := 2361183241434822606848

def specDual7_c0 : Vec 8 :=
(.node
    (.node
      (.node
        sdZero5
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf (-1478372790927765360)) (.leaf 2956745581855530720))) (.node (.node (.leaf 0) (.leaf 1478372790927765360)) sdZero1))
            sdZero3)
          (.node
            sdZero3
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf (-1478372790927765360)))) (.node sdZero1 (.node (.leaf 1478372790927765360) (.leaf 0)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 21383718294787856768)) sdZero1) (.node sdZero1 (.node (.leaf (-2861934905625111824)) (.leaf 0))))
            (.node (.node (.node (.leaf (-2978721497047698456)) (.leaf 0)) (.node (.leaf 0) (.leaf (-2124576837979886672)))) sdZero2))
          (.node
            (.node (.node (.node (.leaf 970931250490398416) (.leaf 0)) (.node (.leaf 3065281060768136656) (.leaf (-20660085029824818656)))) (.node sdZero1 (.node (.leaf (-2094349810277738240)) (.leaf (-8484176253424477488)))))
            (.node (.node (.node (.leaf 1963838416172964568) (.leaf 0)) sdZero1) (.node sdZero1 (.node (.leaf 7804494818845774848) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 21975915192167736) (.leaf 0)) (.node (.leaf 8775426069336173264) (.leaf (-35145656107729028528)))) (.node (.node (.leaf 3000697412239866192) (.leaf 0)) sdZero1))
            sdZero3)
          (.node
            (.node (.node (.node (.leaf (-992907165682566152)) (.leaf 0)) sdZero1) (.node (.node (.leaf 0) (.leaf 4803797406605908656)) sdZero1))
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf 2817983075240776352))) (.node sdZero1 (.node (.leaf (-2861934905625111824)) (.leaf 0))))))))
    (.node
      (.node
        (.node
          (.node
            (.node sdZero2 (.node sdZero1 (.node (.leaf (-23884091150857503228)) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf 17152632752645648642)) sdZero1) (.node sdZero1 (.node (.leaf 0) (.leaf (-35417815868885506000))))))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-97562239853352804720))) (.node (.leaf 22538230002356566308) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf 0) (.leaf 5914581843559963754)) (.node (.leaf 31021346100156382580) (.leaf 0))) (.node sdZero1 (.node (.leaf 0) (.leaf 59758510792560548786))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-1449319823274993756)) (.leaf 0)) sdZero1) (.node (.node (.leaf 15519747447934595864) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 0) (.leaf 17302597948785268482)) sdZero1) (.node (.node (.leaf (-11959641558558455312)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-14952604496787548014)) (.leaf 0)) (.node (.leaf 10613780410057518392) (.leaf 0))) (.node (.node (.leaf (-21858064772327207530)) (.leaf 0)) sdZero1))
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 8222938075223438621) (.leaf 41902967721064705578)) sdZero1) (.node (.node (.leaf (-18431690481812009546)) (.leaf (-50943403910454923224))) (.node (.leaf 34951361329690202759) (.leaf 0))))
            (.node (.node (.node (.leaf (-12248926000448988907)) (.leaf 0)) (.node (.leaf (-18554705998589007946)) (.leaf 0))) (.node sdZero1 (.node (.leaf 2776322551820787789) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 14704483310334745486) (.leaf 0)) (.node (.leaf 2229391994615436738) (.leaf (-15945664288465048404)))) sdZero2)
            (.node (.node (.node (.leaf 9695057597683611178) (.leaf 0)) (.node (.leaf 0) (.leaf 21171760170663887604))) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-6773618251948444865)) (.leaf 48957162969302172252)) (.node (.leaf (-9734843849096819370)) (.leaf 0))) (.node (.node (.leaf 5494277460356556908) (.leaf 0)) (.node (.leaf (-8644611933237982167)) (.leaf 3334897789624342630))))
            (.node (.node (.node (.leaf (-20320854755845334595)) (.leaf 0)) (.node (.leaf (-28107690418826297100)) (.leaf 17632509227428286752))) (.node (.node (.leaf 4390842366084769140) (.leaf 0)) (.node (.leaf 18885092301773879927) (.leaf 0)))))
          (.node
            sdZero3
            (.node (.node sdZero1 (.node (.leaf 34906161781966878558) (.leaf 0))) sdZero2))))))

def specDual7_c1 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf (-15871399318045713733)))) (.node sdZero1 (.node (.leaf 0) (.leaf (-27816603944234582337)))))
            (.node (.node (.node (.leaf 0) (.leaf (-63312021233938861335))) sdZero1) (.node (.node (.leaf 11676095645980429166) (.leaf 0)) (.node (.leaf (-5245240207548314986)) (.leaf 69754334642993836616)))))
          (.node
            (.node (.node (.node (.leaf 20999403544901554079) (.leaf 0)) sdZero1) sdZero2)
            (.node (.node (.node (.leaf (-10297180011206930394)) (.leaf 0)) (.node (.leaf 34538870055700257779) (.leaf (-25577905533720784445)))) (.node sdZero1 (.node (.leaf 0) (.leaf (-20740565096235879404)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 15836304191590568755) (.leaf 0)) (.node (.leaf 0) (.leaf 49848725277943356105))) (.node (.node (.leaf (-16423925065558477629)) (.leaf 0)) (.node (.leaf 13828538333227857260) (.leaf 0))))
            (.node (.node (.node (.leaf 7066886701465113599) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 5037224946477681804) (.leaf 0)) (.node (.leaf 0) (.leaf 9851220349403231787))) sdZero2)
            (.node (.node (.node (.leaf 0) (.leaf 41732652287980342986)) sdZero1) (.node (.node (.leaf 6807288028416570962) (.leaf 0)) (.node (.leaf 5406525926485172712) (.leaf 0)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-17894537031388435793)) (.leaf 0)) sdZero1) (.node (.node (.leaf 0) (.leaf (-42824458213852961326))) sdZero1))
            (.node (.node (.node (.leaf 22014312781902410953) (.leaf 0)) (.node (.leaf 11266684639166088405) (.leaf (-52656135315291185622)))) sdZero2))
          (.node
            (.node sdZero2 (.node (.node (.leaf 19571464374290429958) (.leaf 0)) sdZero1))
            (.node (.node sdZero1 (.node (.leaf (-32268415091857647662)) (.leaf 0))) (.node (.node (.leaf 27529306926854498261) (.leaf 0)) (.node (.leaf 33816536612352676556) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 18504108990244744280) (.leaf 0)) sdZero1) (.node (.node (.leaf 0) (.leaf (-15244609129167955900))) sdZero1))
            (.node (.node (.node (.leaf 18986927774967607693) (.leaf 0)) (.node (.leaf 0) (.leaf 66825597548649592077))) sdZero2))
          (.node
            (.node (.node sdZero1 (.node (.leaf 94153119037448172013) (.leaf 0))) (.node (.node (.leaf 20470751452564613862) (.leaf 151576553781703089867)) (.node (.leaf (-33673941498926853832)) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf 166738665717238121524)) (.node (.leaf (-71124640605595593919)) (.leaf 0))) sdZero2)))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf (-30340870814449781168)) (.leaf (-44144245030681963049)))) sdZero2)
            (.node (.node (.node (.leaf 23392765384042302839) (.leaf 0)) sdZero1) (.node (.node (.leaf 0) (.leaf (-77181527621832211441))) (.node (.leaf 8145533449218862757) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 2891481287140565249) (.leaf 0)) (.node (.leaf 7353202603445080804) (.leaf 0))) (.node (.node (.leaf (-44313508857543762135)) (.leaf 0)) (.node (.leaf 28573263026130527684) (.leaf 0))))
            (.node (.node (.node (.leaf (-40879146739448153225)) (.leaf 0)) (.node (.leaf (-58338797014686323229)) (.leaf (-51843558956259823832)))) (.node (.node (.leaf 13267200187356044939) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-3454909020180756190)) (.leaf 0)) sdZero1) sdZero2)
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf 146818945213468645887))) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-4624279601203475596)) (.leaf 0)) (.node (.leaf 0) (.leaf 24232491831416353978))) (.node (.node (.leaf (-24508667531905610769)) (.leaf 0)) (.node (.leaf (-38664734906292348119)) (.leaf 0))))
            (.node (.node (.node (.leaf 3165294864014156780) (.leaf 28588155541461866361)) sdZero1) (.node (.node (.leaf 3662922949036158602) (.leaf 0)) sdZero1)))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 17894537031388435793) (.leaf 0)) (.node (.leaf 0) (.leaf 26498868401221689384))) (.node (.node (.leaf (-18953295669650049606)) (.leaf 0)) (.node (.leaf 27855557759208528569) (.leaf (-31800999159240199186)))))
            (.node (.node sdZero1 (.node (.leaf 32425715515991876810) (.leaf (-81125381219330081716)))) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-9379942693671390327)) (.leaf 0)) (.node (.leaf 27583976461493997791) (.leaf 36779010266389894946))) (.node (.node (.leaf (-5092329102766207597)) (.leaf 22100797706386203408)) sdZero1))
            (.node (.node (.node (.leaf 0) (.leaf 24340762837791781410)) (.node (.leaf 56164759708765009472) (.leaf 0))) (.node (.node (.leaf (-7868031751382159752)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 8856868215170515334) (.leaf 0)) sdZero1) (.node (.node (.leaf 0) (.leaf (-59092691866618588510))) (.node (.leaf 35547893015382284440) (.leaf 0))))
            (.node (.node (.node (.leaf 4631637201494333412) (.leaf 0)) (.node (.leaf 23458439282787295781) (.leaf 0))) (.node (.node (.leaf (-30250336030941811134)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 12333752889696377734) (.leaf 0)) sdZero1) sdZero2)
            (.node (.node (.node (.leaf (-14319457487382269951)) (.leaf 0)) sdZero1) sdZero2))))))

def specDual7_c2 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node sdZero2 (.node (.node (.leaf (-65122280750817327878)) (.leaf 0)) (.node (.leaf (-103065039651379808368)) (.leaf 209057338731912063272))))
            (.node (.node (.node (.leaf (-4609195971595429120)) (.leaf 0)) sdZero1) (.node (.node (.leaf 75437158900501458821) (.leaf 421803905133902652656)) (.node (.leaf (-132653357982017882322)) (.leaf 0)))))
          (.node
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf 32789534168902235413))) (.node (.node (.leaf (-25594654908866657509)) (.leaf 0)) (.node (.leaf (-57034642573773519615)) (.leaf (-70916725215125973028)))))
            (.node (.node (.node (.leaf (-9273445284447164372)) (.leaf (-77229252978073723495))) sdZero1) (.node (.node (.leaf 0) (.leaf 250122297866993579481)) (.node (.leaf 98984268826097466367) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-24569328012183247253))) (.node (.leaf 76045880577729677853) (.leaf 0))) (.node (.node (.leaf (-10766535432280881676)) (.leaf (-135856434783478708424))) sdZero1))
            (.node (.node (.node (.leaf (-629335828394351338)) (.leaf 0)) sdZero1) (.node (.node (.leaf 0) (.leaf 417129522622761000974)) (.node (.leaf (-23313598482151623211)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 4695164001477776452) (.leaf 160011162570906392751)) sdZero1) (.node (.node (.leaf (-14712067227227661219)) (.leaf 0)) (.node (.leaf 77050855859974299469) (.leaf 0))))
            (.node (.node (.node (.leaf (-53008191437993369)) (.leaf 0)) (.node (.leaf 0) (.leaf 242795327473222735028))) (.node sdZero1 (.node (.leaf (-43030923893019019288)) (.leaf 0)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-6853447680115973583)) (.leaf 0)) (.node (.leaf 0) (.leaf (-83626339961625673106)))) (.node (.node (.leaf 26203563362152575082) (.leaf (-137171674198656874139))) sdZero1))
            (.node (.node (.node (.leaf (-11582770741652106885)) (.leaf 0)) sdZero1) (.node (.node (.leaf 4351431777824922291) (.leaf 0)) (.node (.leaf (-89035981144077576553)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-13319821112087102008)) (.leaf 120021449033128488449)) (.node (.leaf (-94179241778635342345)) (.leaf 0))) (.node (.node (.leaf 37914125460057216386) (.leaf (-181888421806645872887))) sdZero1))
            (.node (.node (.node (.leaf 19198826354273752988) (.leaf 0)) sdZero1) (.node (.node (.leaf 242834298051660764) (.leaf (-53194984263511933310))) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-15326379512951934896)) (.leaf 0)) (.node (.leaf 0) (.leaf (-145877239890269379651)))) (.node sdZero1 (.node (.leaf (-53938428793449085522)) (.leaf (-9895964970662759470)))))
            (.node (.node (.node (.leaf (-9257481332413829283)) (.leaf 0)) (.node (.leaf 0) (.leaf (-232277239942057526362)))) (.node (.node (.leaf (-44233822213064260394)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 31292910544900245588) (.leaf 0)) (.node (.leaf 61549272603733495381) (.leaf 96493936819793151273))) (.node (.node (.leaf (-24334742726327767650)) (.leaf 0)) (.node (.leaf (-8266173460737307114)) (.leaf 0))))
            (.node (.node sdZero1 (.node (.leaf (-4347517283515682356)) (.leaf 0))) (.node (.node (.leaf 17329612967400016985) (.leaf 0)) sdZero1))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 415777347221349607024)) (.node (.leaf (-129335941790003420824)) (.leaf 0))) (.node (.node (.leaf (-2712101832777018726)) (.leaf 0)) (.node (.leaf 0) (.leaf 146362149123961286559))))
            (.node (.node (.node (.leaf 0) (.leaf 328435792913582593723)) sdZero1) (.node (.node (.leaf (-27217614835535674333)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-14906663316718667706)) (.leaf 184885551077031368752)) sdZero1) (.node (.node (.leaf 14448263545358740649) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-26476465526980577526)) (.leaf 0)) (.node (.leaf (-160142989244110777387)) (.leaf 103913070150514892338))) (.node (.node (.leaf 25524270856603899971) (.leaf 0)) (.node (.leaf (-128040849872878709)) (.leaf 0))))))
        (.node
          (.node
            (.node sdZero2 (.node (.node (.leaf (-1272941796863405095)) (.leaf 90486161523802014633)) (.node (.leaf (-39902350119636291255)) (.leaf 0))))
            (.node (.node (.node (.leaf 13874263798704823872) (.leaf 0)) (.node (.leaf 48092086335955729839) (.leaf 0))) (.node (.node (.leaf (-33227494889272407035)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 5754626490498921921) (.leaf 0)) (.node (.leaf (-90424490481929089008)) (.leaf (-62914907167440734665)))) (.node (.node (.leaf (-17886009867337241582)) (.leaf 260158059987330720996)) (.node (.leaf 168534998141262919583) (.leaf 0))))
            (.node (.node (.node (.leaf 11219356961221349216) (.leaf 409766050614621035215)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-15109714423780357475)) (.leaf 0)) (.node (.leaf (-67316867419113279686)) (.leaf (-309515788142972404202)))) (.node sdZero1 (.node (.leaf (-16851833503802841951)) (.leaf (-47618835740000990833)))))
            (.node (.node (.node (.leaf (-5890764325125824396)) (.leaf 0)) sdZero1) (.node (.node (.leaf (-18021647870046137774)) (.leaf (-233965529325847449065))) (.node (.leaf 12590129813812554431) (.leaf 0)))))
          (.node
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf 61001516392881097355))) (.node (.node (.leaf (-36043799388585189226)) (.leaf 0)) (.node (.leaf 65276898297566773300) (.leaf 0))))
            (.node (.node (.node (.leaf (-21393359032717212779)) (.leaf (-85629028990978530275))) (.node (.leaf 7163154945939799094) (.leaf 0))) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 41026151293594371978) (.leaf 0)) sdZero1) (.node (.node (.leaf 0) (.leaf 26962309253561930868)) (.node (.leaf (-77219878556960087635)) (.leaf 0))))
            (.node (.node (.node (.leaf 6456479242475209252) (.leaf 0)) sdZero1) (.node (.node (.leaf (-56958899172633685371)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-754465014291163217)) (.leaf (-83242481280302358325))) (.node (.leaf (-53539986020696261630)) (.leaf 0))) (.node (.node (.leaf (-20306752727549772929)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 33916275799372087408) (.leaf 0)) sdZero1) sdZero2))))))

def specDual7_c3 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 10981581051948165529) (.leaf 0)) sdZero1) (.node (.node (.leaf (-63499319133169747394)) (.leaf 0)) (.node (.leaf 45782627626371240025) (.leaf (-45020570548828270004)))))
            (.node (.node (.node (.leaf 7929286517133792054) (.leaf 0)) (.node (.leaf 50523231415061474428) (.leaf (-58984275359519503207)))) (.node (.node (.leaf (-18967372857266189236)) (.leaf 122611618903991524346)) sdZero1)))
          (.node
            (.node sdZero2 (.node (.node (.leaf 4650512663174903058) (.leaf 252765150007258074826)) sdZero1))
            (.node (.node (.node (.leaf 17874374147121680548) (.leaf 182809782415007332106)) (.node (.leaf 78554179254978174007) (.leaf 0))) (.node (.node (.leaf (-13993996636302919339)) (.leaf 182920869247093549504)) (.node (.leaf (-108026786576912492831)) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-24041173529439890510)) (.leaf 0)) sdZero1) (.node (.node (.leaf (-33093975715333128052)) (.leaf (-2016554713147675814))) (.node (.leaf (-7008306189619419925)) (.leaf 0))))
            (.node (.node (.node (.leaf (-7654091229445539819)) (.leaf (-138906713232277615974))) (.node (.leaf 37277679583251519858) (.leaf 0))) sdZero2))
          (.node
            (.node (.node sdZero1 (.node (.leaf 13395498680639303339) (.leaf 0))) (.node (.node (.leaf (-1462700397752502223)) (.leaf 0)) (.node (.leaf 2347487474103444431) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf (-117276649128731951211))) sdZero1) (.node (.node (.leaf (-2350547115924319467)) (.leaf 0)) sdZero1)))))
      (.node
        (.node
          (.node
            (.node sdZero2 (.node (.node (.leaf (-3786599353665783999)) (.leaf 231952324680271393537)) (.node (.leaf 36281241564696766966) (.leaf 0))))
            (.node (.node (.node (.leaf (-19117330025040068133)) (.leaf (-74943370197319801206))) sdZero1) (.node (.node (.leaf 13778431378469998943) (.leaf 0)) (.node (.leaf (-32819576412152455791)) (.leaf 0)))))
          (.node
            (.node sdZero2 (.node sdZero1 (.node (.leaf 23211497231415640376) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf (-160461839356759478422))) (.node (.leaf (-29388490333978678584)) (.leaf 0))) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 11324205429544658428) (.leaf 0)) (.node (.leaf 34946506238782655958) (.leaf (-40739818942073978959)))) (.node (.node (.leaf 54068297472680803895) (.leaf 158329394561983548204)) sdZero1))
            (.node (.node (.node (.leaf (-10106617378690272285)) (.leaf 0)) sdZero1) (.node (.node (.leaf 2394906284065905620) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-7273600225907240616)) (.leaf 0)) (.node (.leaf 69184656544765463977) (.leaf 0))) (.node (.node (.leaf (-10473210138912001465)) (.leaf 0)) sdZero1))
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-10981581051948165529)) (.leaf 0)) sdZero1) (.node (.node (.leaf (-46508813760117952209)) (.leaf (-212554792233919429391))) (.node (.leaf 123824931137700037264) (.leaf 0))))
            (.node (.node (.node (.leaf 6820917604451207092) (.leaf 0)) sdZero1) (.node (.node (.leaf (-28685527844668745949)) (.leaf 0)) (.node (.leaf (-13509514865926860145)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-8285133312939939731)) (.leaf 84827274712230140149)) sdZero1) sdZero2)
            (.node (.node (.node (.leaf (-39779097773043623196)) (.leaf 0)) sdZero1) (.node (.node (.leaf (-40307758098904533483)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf 140929168687337707971))) (.node (.node (.leaf 15427534468099481022) (.leaf (-210600190065632642817))) (.node (.leaf 57903126120800344732) (.leaf 0))))
            (.node (.node (.node (.leaf 24776183036016926627) (.leaf 0)) (.node (.leaf (-72350572613356459421)) (.leaf 0))) (.node (.node (.leaf 17613725969156780422) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 4404860362778774168) (.leaf 0)) (.node (.leaf 20848314188765169468) (.leaf 0))) (.node (.node (.leaf (-7085520382826752695)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 11594061212036501566) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf 269165059733343540459))) (.node (.node (.leaf (-16342869419287343643)) (.leaf 84940054572310529217)) sdZero1))
            (.node (.node (.node (.leaf (-11245829494395440840)) (.leaf 0)) (.node (.leaf 11499945557280333332) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf 5785604432180150971) (.leaf 0)) (.node (.leaf (-56552895478252003339)) (.leaf 0))) (.node (.node (.leaf 4676399427921004768) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 7572122207612803228) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-10764915962776588108)) (.leaf 0)) (.node (.leaf 133367022918677151229) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-17275576273729438214)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 18392679990214910376) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))))

def specDual7_c4 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-348998189713959943030))) (.node (.leaf 100800460928994890430) (.leaf 0))) (.node (.node (.leaf (-159667554122661025577)) (.leaf (-73946029070636666580))) (.node (.leaf (-38730876280789983735)) (.leaf 0))))
            (.node (.node (.node (.leaf 42651315855677541700) (.leaf 0)) (.node (.leaf (-50564031782945730452)) (.leaf (-97426148820829386135)))) (.node (.node (.leaf 91417221592230442107) (.leaf 0)) (.node (.leaf (-26566960805027699328)) (.leaf (-41582511927634273747))))))
          (.node
            (.node (.node (.node (.leaf 47657444869116572689) (.leaf 0)) (.node (.leaf (-27104449994405036526)) (.leaf 154423410172736951381))) (.node (.node (.leaf 109519602544523347280) (.leaf 0)) (.node (.leaf (-52859887749655164229)) (.leaf 363956426155694777149))))
            (.node (.node (.node (.leaf (-33227959319528687280)) (.leaf 0)) (.node (.leaf 170872847638454807530) (.leaf 0))) (.node (.node (.leaf 9960424928428411119) (.leaf 0)) (.node (.leaf (-111881791006216475821)) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-56956419408438746232)) (.leaf 428797477100365596715)) (.node (.leaf 333052296334633440) (.leaf 0))) (.node (.node (.leaf 23030884930722030468) (.leaf 0)) (.node (.leaf (-101060619818348168453)) (.leaf 0))))
            (.node (.node (.node (.leaf (-3973958302943816917)) (.leaf 0)) sdZero1) (.node (.node (.leaf (-12643996892338046865)) (.leaf (-131717074878335268273))) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-13333587878540887461)) (.leaf (-117799044662852423703))) sdZero1) (.node (.node (.leaf 19999266467475101989) (.leaf 0)) (.node (.leaf 0) (.leaf (-185367160014324889061)))))
            (.node (.node (.node (.leaf 0) (.leaf (-445561093905259154292))) (.node (.leaf 74588279718816088355) (.leaf 0))) (.node (.node (.leaf 8879343889203050211) (.leaf 0)) (.node (.leaf 71275749286555464933) (.leaf 0)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-2086214858825542416)) (.leaf (-83216880831556550139))) sdZero1) (.node (.node (.leaf 0) (.leaf 119078472023242951652)) sdZero1))
            (.node (.node (.node (.leaf (-34411416592355904538)) (.leaf 0)) (.node (.leaf 2011419397120042876) (.leaf 37893725841393621648))) (.node (.node (.leaf (-5169837326094342336)) (.leaf 0)) (.node (.leaf 0) (.leaf (-25082260897741392805))))))
          (.node
            (.node (.node sdZero1 (.node (.leaf (-21623802744953051550)) (.leaf (-241087735635590740495)))) (.node (.node (.leaf 0) (.leaf (-36547839268228110489))) (.node (.leaf (-85136885918296839510)) (.leaf 0))))
            (.node (.node (.node (.leaf 29740233333888825310) (.leaf 0)) sdZero1) (.node (.node (.leaf 15757173721278108449) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-926230556722507247)) (.leaf 0)) (.node (.leaf 14245197814579364314) (.leaf (-101430592868951535012)))) (.node (.node (.leaf (-10751815611649430781)) (.leaf (-134677630834596856521))) (.node (.leaf 30515327558339551888) (.leaf 0))))
            (.node (.node (.node (.leaf 5615963752597334546) (.leaf (-26894598595539843017))) sdZero1) (.node (.node (.leaf (-53177044492318512862)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-633780121538849409)) (.leaf 0)) (.node (.leaf (-37367700333039213048)) (.leaf (-227505998387297629199)))) (.node (.node (.leaf (-16962716170272318166)) (.leaf (-29144231403675586296))) sdZero1))
            (.node (.node (.node (.leaf 6184474751018173591) (.leaf 59715806161082738649)) sdZero1) (.node (.node (.leaf 4024061819224029718) (.leaf 0)) sdZero1))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 928020351868840126) (.leaf 0)) (.node (.leaf 238106594951735541425) (.leaf (-451912120222856657180)))) (.node (.node (.leaf 0) (.leaf (-81915378211056173321))) sdZero1))
            (.node (.node (.node (.leaf 25548516419355051506) (.leaf (-118563420493187515007))) (.node (.leaf 56453547772202211914) (.leaf 0))) (.node (.node (.leaf 12412494251736748287) (.leaf 0)) (.node (.leaf 5375098228583766149) (.leaf 382956506602391620099)))))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 440697969065622505076)) (.node (.leaf (-61403829175031041880)) (.leaf 0))) (.node (.node (.leaf 25900295072122810661) (.leaf 0)) (.node (.leaf 36591007751940453886) (.leaf 427763298485731694387))))
            (.node (.node (.node (.leaf (-15526125011518928302)) (.leaf 446091462160494863284)) (.node (.leaf 124327770296732209159) (.leaf 0))) (.node (.node (.leaf (-10241921425725857410)) (.leaf 0)) (.node (.leaf (-7013244737662509959)) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-1003390506039127906)) (.leaf 0)) (.node (.leaf 66271822558666228732) (.leaf 339650462354456978962))) (.node (.node (.leaf 12072892627938717875) (.leaf (-192923561422244495452))) (.node (.leaf (-834492951462928838)) (.leaf 0))))
            (.node (.node (.node (.leaf 13294803899658027773) (.leaf 0)) (.node (.leaf 47963353493594111617) (.leaf (-210041790776510336761)))) (.node (.node (.leaf 25295033138984851016) (.leaf 82330869923734671635)) (.node (.leaf (-137588663451573686435)) (.leaf 0)))))
          (.node
            (.node (.node sdZero1 (.node (.leaf (-32699881498668037733)) (.leaf 202010079166752416789))) (.node (.node (.leaf 26281708415363752759) (.leaf 0)) (.node (.leaf (-41144249697505081791)) (.leaf 0))))
            (.node (.node (.node (.leaf (-37492961454087410752)) (.leaf (-171340005078229104851))) sdZero1) (.node (.node (.leaf (-16039735268996537074)) (.leaf 0)) sdZero1)))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-3451279105965320438)) (.leaf 0)) (.node (.leaf 0) (.leaf 25859316819788845184))) (.node (.node (.leaf 502929064172650393) (.leaf 55195575578649991446)) sdZero1))
            (.node (.node (.node (.leaf 0) (.leaf 174961000634705858112)) sdZero1) (.node (.node (.leaf 14596899335986664092) (.leaf 0)) (.node (.leaf (-6069008681650306860)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 11414329339987850570) (.leaf 0)) (.node (.leaf 99213950278445042579) (.leaf 0))) (.node (.node (.leaf 49703317313346209395) (.leaf 283292569812688521674)) (.node (.leaf (-192347963068179636013)) (.leaf 0))))
            (.node (.node (.node (.leaf 14925969620638774723) (.leaf 0)) (.node (.leaf (-213721750411363289395)) (.leaf 0))) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-17412418258015242033)) (.leaf 0)) (.node (.leaf (-102194750977374620090)) (.leaf 0))) (.node (.node (.leaf (-10852211042334052119)) (.leaf 23010941644018534091)) (.node (.leaf (-80194529582876467527)) (.leaf 0))))
            (.node (.node (.node (.leaf 12035336002876963958) (.leaf 0)) (.node (.leaf 24872790447973965837) (.leaf 0))) (.node (.node (.leaf 18301296672624744142) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-44862252565572923959)) (.leaf 357183140146899188715)) (.node (.leaf (-16638542225069520529)) (.leaf 0))) (.node (.node (.leaf (-18590537199149825763)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-4165030911944914022)) (.leaf 0)) sdZero1) sdZero2))))))

def specDual7_c5 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-15642957247795110661)) (.leaf (-295891568624105515029))) (.node (.leaf 256204383667833338060) (.leaf 0))) (.node (.node (.leaf 82523860998191450071) (.leaf 0)) (.node (.leaf (-11945968911818697476)) (.leaf 0))))
            (.node (.node (.node (.leaf (-14610122134898440315)) (.leaf 0)) (.node (.leaf (-80075769716207744743)) (.leaf (-197408372204307364121)))) (.node sdZero1 (.node (.leaf (-87439393692544841004)) (.leaf 124705625948539140487)))))
          (.node
            (.node (.node (.node (.leaf 6870666917120276322) (.leaf 0)) (.node (.leaf (-16931478826044862965)) (.leaf 0))) (.node (.node (.leaf (-16053532837479919139)) (.leaf (-454529256439004394334))) (.node (.leaf 46883149879267801706) (.leaf 0))))
            (.node (.node (.node (.leaf 3946398291662269470) (.leaf (-99018797372308101842))) sdZero1) (.node (.node (.leaf 2541446006269881744) (.leaf (-45409439771403367970))) (.node (.leaf (-32548820186922836406)) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-529366904335390827273))) sdZero1) (.node (.node (.leaf (-30707455466176880263)) (.leaf 167864388481099297538)) sdZero1))
            (.node (.node (.node (.leaf (-15768021569413514938)) (.leaf 0)) (.node (.leaf (-96658632345019752315)) (.leaf (-5835453229702937500)))) (.node (.node (.leaf (-8535083623079477575)) (.leaf 0)) (.node (.leaf 21461802344962780646) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-27643553573371718886)) (.leaf 0)) (.node (.leaf 0) (.leaf 88265318710165773123))) (.node (.node (.leaf (-15910037289792589046)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 2154844452392792805) (.leaf 0)) (.node (.leaf 58184250797163446683) (.leaf 0))) (.node (.node (.leaf 14388479709826576792) (.leaf 0)) sdZero1)))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 9522247913856786080) (.leaf (-269784755864262171481))) sdZero1) (.node (.node (.leaf 37517970689655798331) (.leaf 10246152837650823665)) (.node (.leaf (-15599989306784332968)) (.leaf 0))))
            (.node (.node (.node (.leaf (-9851956151889282934)) (.leaf 0)) (.node (.leaf (-35283101210497150985)) (.leaf 293447827970462160440))) sdZero2))
          (.node
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf 590173355570013131589))) (.node (.node (.leaf (-9349018984972941530)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-15584578001775336874)) (.leaf 217385943440326665772)) sdZero1) (.node (.node (.leaf (-28368831713033367310)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 33547062912154476376) (.leaf 0)) (.node (.leaf 0) (.leaf 511819429134229588098))) (.node (.node (.leaf 4214688977159526415) (.leaf (-285454292432089565252))) sdZero1))
            (.node (.node (.node (.leaf (-5259458961939819547)) (.leaf 0)) (.node (.leaf (-66785855209918052807)) (.leaf 0))) (.node (.node (.leaf (-34769157432770442800)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-25103380071523698895)) (.leaf 0)) (.node (.leaf 64392201674092133780) (.leaf 0))) (.node (.node (.leaf (-85140152943748973850)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 2032351577926059163) (.leaf 0)) sdZero1) sdZero2)))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 2361182632703556527) (.leaf 0)) sdZero1) (.node (.node (.leaf (-25147670807442774355)) (.leaf 343126850560106438429)) (.node (.leaf (-11510210030784801702)) (.leaf 0))))
            (.node (.node (.node (.leaf (-9969976745782548613)) (.leaf 0)) sdZero1) (.node (.node (.leaf (-11588505782507252975)) (.leaf 0)) (.node (.leaf 14552060577497859483) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-31890250833023256014)) (.leaf 0)) sdZero1) (.node (.node (.leaf 5399017786390413721) (.leaf 111559716192386037458)) (.node (.leaf 39983725115315100304) (.leaf 0))))
            (.node (.node (.node (.leaf (-17947477088420507185)) (.leaf 0)) (.node (.leaf 36242255967037707970) (.leaf 0))) sdZero2)))
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf (-49922828789679896338)) (.leaf (-165520773822599471615)))) (.node sdZero1 (.node (.leaf 26510842723173634243) (.leaf 0))))
            (.node (.node (.node (.leaf 21536241498310460493) (.leaf 268965902547063826391)) (.node (.leaf 50562297111527890648) (.leaf 0))) (.node (.node (.leaf 15555093670440513347) (.leaf 0)) sdZero1)))
          (.node
            (.node sdZero2 (.node (.node (.leaf (-3516679252114039910)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-7512181243537022043)) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf (-14512600287687176654)) (.leaf 46826336162334244677))) (.node (.node (.leaf (-51113725651352732679)) (.leaf 0)) (.node (.leaf 144940853712349873178) (.leaf 0))))
            (.node (.node (.node (.leaf 16764162280961713904) (.leaf 0)) (.node (.leaf 78695128074996151572) (.leaf 0))) (.node (.node (.leaf 6658408926466024111) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-36108316915989357053)) (.leaf 0)) (.node (.leaf (-46437248166289450460)) (.leaf 0))) (.node (.node (.leaf 27264912252201325370) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-25888377894434881104)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-2353295522096361294)) (.leaf 63980008727381434204)) (.node (.leaf (-90367155032877601000)) (.leaf 0))) (.node (.node (.leaf (-3396711877895386478)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-2441014404465635610)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 18067577494589402470) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))))

def specDual7_c6 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 17158458183559522533) (.leaf 0)) sdZero1) (.node (.node (.leaf 16448234904127135299) (.leaf (-212507917618430762579))) (.node (.leaf 162261925300326040402) (.leaf 0))))
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf (-206254322834629432311)))) (.node sdZero1 (.node (.leaf (-225786300243727757497)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 7039415077350228151) (.leaf 0)) (.node (.leaf 0) (.leaf (-8964617911917575291)))) (.node (.node (.leaf 56623577941984145820) (.leaf 0)) (.node (.leaf 12716186006712027081) (.leaf 0))))
            (.node (.node (.node (.leaf 916794709715608975) (.leaf (-70093177483133117933))) (.node (.leaf 127563602765767431820) (.leaf 0))) (.node (.node (.leaf (-26082307195721123187)) (.leaf (-104376927665257309093))) (.node (.leaf (-151035482953395743232)) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-7351213312817153958)) (.leaf 0)) (.node (.leaf 0) (.leaf 337365780014713872282))) (.node (.node (.leaf 0) (.leaf (-19461351565404374330))) (.node (.leaf (-53812935061039192456)) (.leaf 0))))
            (.node (.node (.node (.leaf (-33077435627154030371)) (.leaf 155531043643633406990)) sdZero1) (.node sdZero1 (.node (.leaf (-106219429122638806007)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 36024636482552641916) (.leaf 0)) (.node (.leaf (-88762605841854929873)) (.leaf (-29168860956911253551)))) (.node (.node (.leaf 0) (.leaf 23508326989519088810)) (.node (.leaf 25334845630279652414) (.leaf 0))))
            (.node (.node (.node (.leaf 34739741187265884245) (.leaf (-124296046436469230667))) sdZero1) (.node (.node (.leaf 19018447259381783344) (.leaf 0)) sdZero1)))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 47629383046304258683) (.leaf 0)) (.node (.leaf 35838542934560389582) (.leaf 0))) (.node (.node (.leaf 15494972260808537025) (.leaf 0)) (.node (.leaf (-53674994257085837581)) (.leaf (-391289363754546819201)))))
            (.node (.node (.node (.leaf 0) (.leaf (-223708132890929143058))) sdZero1) (.node (.node (.leaf (-842208168759577164)) (.leaf 203673940957105502289)) (.node (.leaf (-3757338423220558656)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 9058490648080678850) (.leaf 0)) (.node (.leaf 60598231522748930448) (.leaf (-118266197409054308808)))) (.node (.node (.leaf (-5959239077235533730)) (.leaf 3879211203599830620)) (.node (.leaf (-124072450822850313091)) (.leaf 0))))
            (.node (.node (.node (.leaf 9078677718909195220) (.leaf 74849607157277128605)) (.node (.leaf (-103815847478864413523)) (.leaf 0))) (.node (.node (.leaf 11250033751400393288) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf (-6409402499462364033)) (.leaf (-203951731075133303783)))) (.node (.node (.leaf (-4640510188966325558)) (.leaf (-5820255264721110))) (.node (.leaf 2745772944794256484) (.leaf 0))))
            (.node (.node (.node (.leaf 25544190924476979855) (.leaf (-189983165963348035441))) (.node (.leaf 37417095697932985294) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf 25192478626804551423) (.leaf 0)) sdZero1) (.node (.node (.leaf 15888380931675349531) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-20541668258928180664)) (.leaf 0)) sdZero1) sdZero2)))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 263698439298842477685) (.leaf (-444866817556435304942)))) (.node (.node (.leaf 0) (.leaf 317501580629955830948)) (.node (.leaf (-320487836968016272612)) (.leaf 0))))
            (.node (.node (.node (.leaf 27171891107124958396) (.leaf 0)) sdZero1) (.node (.node (.leaf 4453532262979340975) (.leaf 201682347326550205910)) (.node (.leaf (-48704332164199058200)) (.leaf 0)))))
          (.node
            (.node (.node sdZero1 (.node (.leaf (-30024911029034193783)) (.leaf 219675597645921044138))) (.node (.node (.leaf 5509791294372299997) (.leaf (-80879312351399066323))) sdZero1))
            (.node (.node (.node (.leaf 9701548068739192977) (.leaf (-129414868180114160698))) (.node (.leaf 14016590229388542777) (.leaf 0))) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-2730228077253027220)) (.leaf 0)) (.node (.leaf 88767611270011887922) (.leaf 0))) (.node (.node (.leaf (-33915102705783640722)) (.leaf 0)) (.node (.leaf (-87343844953171482014)) (.leaf 0))))
            (.node (.node (.node (.leaf (-27850471151987903256)) (.leaf 0)) sdZero1) (.node (.node (.leaf (-71419535677668112125)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-77793404520109123714))) (.node (.leaf 19138057545580306179) (.leaf 0))) (.node (.node (.leaf (-78664912374641900845)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 11976771527589812450) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 86464803139540862) (.leaf 0)) (.node (.leaf (-15446415315049848095)) (.leaf 62771507472024805211))) (.node (.node (.leaf 0) (.leaf 248468986390949080619)) (.node (.leaf (-86972594975489139114)) (.leaf 0))))
            (.node (.node (.node (.leaf (-43147161714057418910)) (.leaf 175681543681771652764)) sdZero1) (.node (.node (.leaf (-51623857670792241523)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 45653044268012056513)) (.node (.leaf (-21900498887810823081)) (.leaf 0))) (.node (.node (.leaf (-1601851720658173636)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 859307796779508909) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-19475148744572555760)) (.leaf 0)) (.node (.leaf 63477557411850346642) (.leaf 0))) (.node (.node (.leaf 10973324470243619011) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 2058353896422446330) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-1087048525964061844)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))))

def specDual7_c7 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-1515500935764411872)) (.leaf 0)) sdZero1) (.node (.node (.leaf 0) (.leaf 425727617934717618564)) (.node (.leaf (-217572912031241238279)) (.leaf 0))))
            (.node (.node (.node (.leaf 20374891096302437669) (.leaf 0)) (.node (.leaf (-14292213326530457583)) (.leaf (-190315607436996962599)))) (.node (.node (.leaf 6777359798147819827) (.leaf (-316663243740909957539))) (.node (.leaf 117726876287577137469) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-6507612264354521027)) (.leaf 0)) (.node (.leaf 43916308188079549652) (.leaf 0))) (.node (.node (.leaf 45652961688053499867) (.leaf 108586461918125453450)) (.node (.leaf 63518901884485006674) (.leaf 0))))
            (.node (.node (.node (.leaf (-19948118594891852030)) (.leaf 0)) (.node (.leaf (-43065789789799192021)) (.leaf 0))) (.node (.node (.leaf (-20036910881551746124)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 23811260474621710267) (.leaf 0)) (.node (.leaf (-47604325335767904781)) (.leaf 127322357312731942165))) (.node (.node (.leaf 15403074429652095843) (.leaf 0)) (.node (.leaf 29858309336073116108) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf 149723871565764773575)) (.node (.leaf (-17960621664905720565)) (.leaf 0))) (.node (.node (.leaf (-27442045430781754569)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 49716620439702376315) (.leaf 0)) sdZero1) (.node (.node (.leaf (-19235412689310855548)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 9962088596784167077) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 3773227946505330721) (.leaf 0))) (.node (.node (.leaf (-2279721308109810053)) (.leaf 0)) (.node (.leaf (-40788346154373341674)) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf 3181613408603965488)) (.node (.leaf 35300847906689610185) (.leaf 0))) (.node (.node (.leaf 7826480398827136127) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-13372272970188394467)) (.leaf 0)) (.node (.leaf (-12346711520748038933)) (.leaf 0))) (.node (.node (.leaf (-13503217759039228034)) (.leaf 0)) sdZero1))
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 12536185192769893359) (.leaf (-201223628191164718326))) (.node (.leaf 57805856372191014027) (.leaf 0))) (.node (.node (.leaf (-24590592553246731722)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-1116951127901170824)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 15819270802627723877) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 62970805628787112) (.leaf 178920793081407437988)) sdZero1) (.node (.node (.leaf 0) (.leaf (-32836197804204135200))) (.node (.leaf 74486649123191671494) (.leaf 0))))
            (.node (.node (.node (.leaf 15492061464564640733) (.leaf 0)) (.node (.leaf (-47128235853788658515)) (.leaf 0))) (.node (.node (.leaf 38504121801058069483) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 7664840176592482580) (.leaf 0)) (.node (.leaf 65594331745960098334) (.leaf 0))) (.node (.node (.leaf 144553389917311179) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-7670891678791030547)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-27600121200206555784)) (.leaf 0)) (.node (.leaf (-69437689566298803861)) (.leaf 0))) (.node (.node (.leaf 8314386497338069416) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 21135314897195035854) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-40746294076166624471)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 33230855464357627354) (.leaf 0))) (.node (.node (.leaf 34867865020207041760) (.leaf 0)) sdZero1))
            sdZero3)
          (.node
            (.node (.node (.node (.leaf 8152879513416573887) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 4287583236968878000) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

def specDual7_c8 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node sdZero2 (.node (.node (.leaf (-83814273582017148182)) (.leaf (-244798038363577427156))) (.node (.leaf (-203830359387818878844)) (.leaf 0))))
            (.node (.node (.node (.leaf (-30039285606479387302)) (.leaf 0)) (.node (.leaf 21334504388003605032) (.leaf 260775176902300039424))) (.node (.node (.leaf 12983234169637559084) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 46433708344597889090) (.leaf 232755283290827003746)) (.node (.leaf 59981779678936563924) (.leaf 0))) (.node (.node (.leaf 22924831418855604414) (.leaf 436746943857882074708)) (.node (.leaf (-113628655263319668238)) (.leaf 0))))
            (.node (.node (.node (.leaf (-33491766680470890882)) (.leaf 160585610051148575338)) sdZero1) (.node (.node (.leaf 78635895751855371776) (.leaf 51770809445950841578)) sdZero1))))
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 37447523307278467242) (.leaf 291011654257259132708))) (.node (.node (.leaf (-35646696055716758586)) (.leaf (-251557720708615452614))) (.node (.leaf (-82821301709403538562)) (.leaf 0))))
            (.node (.node (.node (.leaf (-47278620410508897740)) (.leaf 0)) (.node (.leaf (-194146463902617505104)) (.leaf 0))) (.node (.node (.leaf (-19336956339810673996)) (.leaf 0)) (.node (.leaf (-49824073627136860966)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 15424713164457801106) (.leaf 0)) (.node (.leaf 19131871363193070234) (.leaf (-487682594810989319080)))) (.node (.node (.leaf (-7483495345375394250)) (.leaf 0)) (.node (.leaf (-290963580858960554960)) (.leaf 0))))
            (.node (.node (.node (.leaf (-22661800365909622078)) (.leaf 0)) (.node (.leaf (-141801140960707671304)) (.leaf 431672176733696778784))) (.node (.node (.leaf (-45081858937984599750)) (.leaf 172732615883009943482)) (.node (.leaf 73201004816286669182) (.leaf 0)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 13753884879224076958) (.leaf 0)) (.node (.leaf (-104148041236473054060)) (.leaf 0))) (.node (.node (.leaf 76876421740231247942) (.leaf 0)) (.node (.leaf 0) (.leaf 394639675764416451792))))
            (.node (.node (.node (.leaf 11114640540450084784) (.leaf 0)) (.node (.leaf (-7404298572741595362)) (.leaf (-345501102453674532608)))) (.node (.node (.leaf (-14888066953744173168)) (.leaf (-858774452027070515320))) (.node (.leaf 27372489139448905586) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-35377147006475816006)) (.leaf (-285304579648663829066))) (.node (.leaf (-53257619244512102062)) (.leaf 0))) (.node (.node (.leaf (-8834432933979626784)) (.leaf 0)) (.node (.leaf (-33301149792979888704)) (.leaf 244173095496564523088))))
            (.node (.node sdZero1 (.node (.leaf (-145690970637690812176)) (.leaf 212078400560251022394))) (.node (.node (.leaf 0) (.leaf 259464704602369312518)) (.node (.leaf 91149674186595851012) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 21584008444547978260) (.leaf 0)) (.node (.leaf 5883996161985568350) (.leaf 119235823062686061130))) (.node (.node (.leaf 26094183101395602170) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-14259481801880208318)) (.leaf 0)) (.node (.leaf 48710755914290548688) (.leaf 226240007739470279790))) (.node (.node (.leaf 13118919321894702698) (.leaf 577061028497096941372)) (.node (.leaf 71750019644706687612) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 255419876764040252722)) (.node (.leaf (-33021497953962035522)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-280831535794225692510))) (.node (.leaf 9043709648789877570) (.leaf 0))))
            (.node (.node (.node (.leaf 347493891322214860) (.leaf 0)) (.node (.leaf 28143146168351764776) (.leaf 0))) (.node (.node (.leaf (-10239491897623048128)) (.leaf 0)) sdZero1))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-31393974790192349684)) (.leaf 0)) (.node (.leaf (-51734645160213911496)) (.leaf 928926533793688746760))) (.node (.node (.leaf (-14488865674939228564)) (.leaf 0)) (.node (.leaf 5228156790920648850) (.leaf 250107729634170855024))))
            (.node (.node (.node (.leaf (-10619345455856143886)) (.leaf 0)) (.node (.leaf 19213436010956292726) (.leaf (-463770374501406138422)))) (.node (.node (.leaf 10339361160087624032) (.leaf 0)) (.node (.leaf 11343104589868076242) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-6740424193433858472)) (.leaf 0)) (.node (.leaf (-44788268768701986444)) (.leaf (-464773457243859293858)))) (.node (.node (.leaf (-30070845279821779488)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 8237489751541605102) (.leaf (-141123763908710043138))) sdZero1) (.node (.node (.leaf 4086350024604694808) (.leaf 240435995989647799128)) (.node (.leaf 1725059159762329496) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-34790641057036231790)) (.leaf (-294522459919865126400))) (.node (.leaf 22847195769123539468) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 221294902081285232208)) sdZero1))
            (.node (.node (.node (.leaf (-1342944858829561414)) (.leaf 0)) (.node (.leaf (-5314341502869036036)) (.leaf 0))) (.node (.node (.leaf 8018873003222525124) (.leaf 0)) (.node (.leaf 13197249308509261178) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-38756821277207886458)) (.leaf 97989997879850577952)) (.node (.leaf (-33118641419108699792)) (.leaf 0))) (.node (.node (.leaf (-11833092189106939062)) (.leaf 0)) (.node (.leaf 2819649731902216038) (.leaf 0))))
            (.node (.node (.node (.leaf 41581846759589286316) (.leaf 0)) (.node (.leaf (-5359732409192445110)) (.leaf 0))) (.node (.node (.leaf 18938071121158563584) (.leaf 0)) sdZero1)))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 6970189047425022880) (.leaf 0)) (.node (.leaf (-30945453936280449460)) (.leaf (-298901023851873761352)))) (.node (.node (.leaf (-16680676590671897264)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-28505930902831080772)) (.leaf 0)) (.node (.leaf 0) (.leaf (-343541513282910436412)))) (.node (.node (.leaf (-5922735532492151048)) (.leaf 0)) (.node (.leaf 9251781876917563676) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-38099178982948335774)) (.leaf 0)) (.node (.leaf 21654170357690769874) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf 25916960281872723724) (.leaf (-86061304511248538710))) (.node (.leaf 2261116982847336956) (.leaf 0))) (.node (.node (.leaf 4867617246792804946) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-100011495443771293976))) (.node (.leaf (-18471250088165479144)) (.leaf 0))) (.node sdZero1 (.node (.leaf (-24760716613481728408)) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf (-214485296695266021438))) (.node (.leaf (-27122795751511343168)) (.leaf 0))) (.node (.node (.leaf 4426876273170439866) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-12005975877798110614)) (.leaf (-18736758069315374594))) (.node (.leaf (-20308731834275140254)) (.leaf 0))) (.node (.node (.leaf 13942436624252051202) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-10054936643780171434)) (.leaf 0)) sdZero1) sdZero2))))))

def specDual7_c9 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 23052080503599226116) (.leaf 0)) (.node (.leaf 33233229223012831982) (.leaf (-450586593266246193542)))) (.node (.node (.leaf 0) (.leaf 531772223102058239754)) sdZero1))
            (.node (.node (.node (.leaf (-41322587612100163448)) (.leaf 535808958607203203675)) sdZero1) (.node (.node (.leaf (-1220628647190780808)) (.leaf 0)) (.node (.leaf 14789103920734565148) (.leaf (-551122287800558314468))))))
          (.node
            (.node (.node (.node (.leaf (-27848242672181156156)) (.leaf (-207018480885910097711))) (.node (.leaf (-12238290806177077952)) (.leaf 0))) (.node (.node (.leaf (-35182998050988139796)) (.leaf (-162396631986805743254))) (.node (.leaf (-32332272524657273780)) (.leaf 0))))
            (.node (.node (.node (.leaf (-9185716300549694244)) (.leaf 225091284400484900775)) (.node (.leaf (-15165469286701425516)) (.leaf 0))) (.node (.node (.leaf (-14814228104743796400)) (.leaf 0)) (.node (.leaf 8184573308052177584) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-30409645941431316456)) (.leaf 439766081769053153588)) (.node (.leaf (-1574808789923145942)) (.leaf 0))) (.node (.node (.leaf (-9733149683975193956)) (.leaf 0)) (.node (.leaf 977255913464637700) (.leaf 197752006159102687898))))
            (.node (.node (.node (.leaf 0) (.leaf 144428573682224683988)) sdZero1) (.node (.node (.leaf 2191544446113290246) (.leaf (-388427661070514754194))) (.node (.leaf 16508353167688223486) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-5314624923166934342)) (.leaf 160869166979962997782)) (.node (.leaf (-443953076983965474)) (.leaf 0))) (.node (.node (.leaf (-15818147326330961528)) (.leaf 218235504868716519636)) (.node (.leaf 16241068162430048790) (.leaf 0))))
            (.node (.node sdZero1 (.node (.leaf 20405588575896360246) (.leaf 0))) (.node (.node (.leaf (-9608385538839957520)) (.leaf 0)) sdZero1)))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 58209488071089476070) (.leaf 0)) (.node (.leaf 38833819955796894078) (.leaf 278641072644843635286))) (.node (.node (.leaf 9272200788048715552) (.leaf 0)) (.node (.leaf 52041873444710776684) (.leaf (-79946386523980848522)))))
            (.node (.node (.node (.leaf (-16746000164487954104)) (.leaf 0)) (.node (.leaf 4210422734395686522) (.leaf 64887435912011626278))) (.node (.node (.leaf 0) (.leaf (-108083632427704750574))) (.node (.leaf 4236034395118565186) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 12532885282771305660) (.leaf 0)) (.node (.leaf 18175832788532939576) (.leaf 0))) (.node (.node (.leaf (-6048531433772223268)) (.leaf 240361462011549166222)) (.node (.leaf 30107605905559656796) (.leaf 0))))
            (.node (.node (.node (.leaf 33185996953493738390) (.leaf 28689511043793072128)) (.node (.leaf 22751994229333921896) (.leaf 0))) (.node (.node (.leaf (-21837763799853228836)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-17771929776834553144)) (.leaf (-161517323785400214456))) (.node (.leaf (-30149344743825949858)) (.leaf 0))) (.node (.node (.leaf (-1798003124454968592)) (.leaf (-404420527814129277210))) (.node (.leaf 42084748072322540558) (.leaf 0))))
            (.node (.node (.node (.leaf 14049648875225805134) (.leaf (-189247802607161398964))) (.node (.leaf (-8886570570625405364)) (.leaf 0))) (.node (.node (.leaf (-6865845656575436994)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 25918222994927638088) (.leaf (-207308867284053498998))) (.node (.leaf (-16776337602270731462)) (.leaf 0))) (.node (.node (.leaf (-13267358442718512192)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 3678620003530280936) (.leaf 0)) sdZero1) sdZero2)))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf (-62523411847403729616)) (.leaf 0))) (.node (.node (.leaf 10083565831597273902) (.leaf (-79392054465424789548))) (.node (.leaf 79154807407462553714) (.leaf 0))))
            (.node (.node (.node (.leaf (-169253235988519184)) (.leaf 0)) (.node (.leaf 59670566743318136174) (.leaf (-56292391050504339458)))) (.node (.node (.leaf (-9011052613950140566)) (.leaf 586515939946289481756)) (.node (.leaf (-7823424360796095584)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 12964637603551924424) (.leaf 0)) (.node (.leaf (-15233909972117058120)) (.leaf 193327989649625517536))) (.node (.node (.leaf (-23086730826917099560)) (.leaf (-161750828367964068224))) (.node (.leaf (-15920107866722417138)) (.leaf 0))))
            (.node (.node (.node (.leaf (-1176157975251685580)) (.leaf 0)) (.node (.leaf (-3798398475886804362)) (.leaf 0))) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 5669088406586262976) (.leaf 422680488099831318234)) (.node (.leaf (-3579890460852084444)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-100870385841808899116))) (.node (.leaf (-4677210456583946400)) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf (-355107478615334364114))) (.node (.leaf 27853203700006843868) (.leaf 0))) (.node (.node (.leaf 25413809414709022234) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 22529434179162334262) (.leaf 0)) (.node (.leaf 13341908513627467344) (.leaf 0))) (.node (.node (.leaf 7556464058739091344) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 20324053658650912732) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 23128070387099358250) (.leaf (-383824380333740258310))) (.node (.leaf (-57733963728416464428)) (.leaf 0))) (.node (.node (.leaf (-504973820657848504)) (.leaf 0)) (.node (.leaf (-70756481910646752660)) (.leaf 0))))
            (.node (.node (.node (.leaf (-15814101730306363336)) (.leaf 45943814765654083096)) sdZero1) (.node (.node (.leaf (-4338831551102519760)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node sdZero1 (.node (.leaf 6336544647322179648) (.leaf 0))) (.node (.node (.leaf 22737013952470780920) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-8633782313562374262)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 44948369674625499784) (.leaf (-75352339789042173096))) (.node (.leaf (-18304594634465837848)) (.leaf 0))) (.node (.node (.leaf 8105802656102364290) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-18614282326758993066)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 11694748419537779108) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))))

def specDual7_c10 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 11264835863519818950) (.leaf 0)) (.node (.leaf 167468761832058837924) (.leaf 0))) (.node (.node (.leaf (-47837474738488162808)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 43202969480316072608) (.leaf (-77790725836715027220))) sdZero1) (.node (.node (.leaf 43616216770294436564) (.leaf (-79334976732645994624))) (.node (.leaf 13963897348483432140) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-55708175622283186646)) (.leaf 0)) (.node (.leaf (-82628727243752596350)) (.leaf (-111377517144569237070)))) (.node (.node (.leaf (-23752260925735914898)) (.leaf 0)) (.node (.leaf 54622521930588714224) (.leaf 305484825804653209506))))
            (.node (.node (.node (.leaf 41249425622959692144) (.leaf 0)) (.node (.leaf (-12055953574378744968)) (.leaf 0))) (.node (.node (.leaf (-16717563859384168884)) (.leaf (-39784939621902415006))) (.node (.leaf (-6333771880713750960)) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-174437536939604512056))) (.node (.leaf (-40286678170704828808)) (.leaf 0))) (.node sdZero1 (.node (.leaf 79166798602954395990) (.leaf (-132605943003891748010)))))
            (.node (.node sdZero1 (.node (.leaf (-16377123672768145078)) (.leaf (-257734264048560793588)))) (.node (.node (.leaf 17699708194262170058) (.leaf 231737778889581189888)) (.node (.leaf 29267529027652466522) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 12529003743552971732) (.leaf 0)) (.node (.leaf 18771467086134272832) (.leaf 0))) (.node (.node (.leaf (-37642955554667133170)) (.leaf 0)) (.node (.leaf 52987096107952552008) (.leaf 0))))
            (.node (.node (.node (.leaf 12943181309048379454) (.leaf (-326783069348152427338))) (.node (.leaf 54402408194997394100) (.leaf 0))) (.node (.node (.leaf 18564492054436090252) (.leaf 0)) sdZero1)))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-7111169450553385278)) (.leaf 0)) (.node (.leaf (-48359472803218847754)) (.leaf 0))) (.node (.node (.leaf 4442167535899229346) (.leaf 363777973550108398024)) (.node (.leaf 24235396581798580206) (.leaf 0))))
            (.node (.node sdZero1 (.node (.leaf (-2672819602621350)) (.leaf 0))) (.node (.node (.leaf 7660960847501445906) (.leaf (-38101141949972436534))) (.node (.leaf (-17119913142118444798)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-10160920439411783812)) (.leaf 82560888806786357718)) (.node (.leaf (-24151805549074867116)) (.leaf 0))) (.node (.node (.leaf (-3243078863680781726)) (.leaf 0)) (.node (.leaf 28600283533535119938) (.leaf 0))))
            (.node (.node (.node (.leaf (-12335389403059227060)) (.leaf 146357732527232510864)) (.node (.leaf (-15706768544557674516)) (.leaf 0))) (.node (.node (.leaf 13726957059931129798) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-18740035999337167374)) (.leaf 0)) (.node (.leaf 31835410009371148740) (.leaf (-125066742394681642994)))) (.node (.node (.leaf 0) (.leaf 108421833549995328630)) (.node (.leaf (-18285248157994431510)) (.leaf 0))))
            (.node (.node (.node (.leaf (-14779845330389240066)) (.leaf 0)) sdZero1) (.node (.node (.leaf 8126887119552700178) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 70963097616411575296)) (.node (.leaf (-39626387674366551744)) (.leaf 0))) (.node (.node (.leaf (-16125882553970736280)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 5533728950371399112) (.leaf 0)) sdZero1) sdZero2)))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 11254494824784868512) (.leaf 0)) (.node (.leaf (-113198268562042589364)) (.leaf 880215967243505324258))) (.node (.node (.leaf 11390852567377820044) (.leaf 0)) (.node (.leaf (-32121327799147875808)) (.leaf (-109305475034410182196)))))
            (.node (.node (.node (.leaf 0) (.leaf (-423517024874305230062))) (.node (.leaf (-18205021537653881216)) (.leaf 0))) (.node (.node (.leaf 29703392388939944468) (.leaf 119629157379833229224)) (.node (.leaf (-11783962699179475196)) (.leaf 0)))))
          (.node
            (.node (.node sdZero1 (.node (.leaf (-48523937226860082298)) (.leaf (-92805398839012492570)))) (.node (.node (.leaf 25516570526975586032) (.leaf 23474704188025638984)) (.node (.leaf (-58027991693896042480)) (.leaf 0))))
            (.node (.node (.node (.leaf (-3011843113723640642)) (.leaf 0)) (.node (.leaf (-65426737549575817520)) (.leaf 0))) (.node (.node (.leaf (-12754192647205499490)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 24410251522271615088) (.leaf 0)) (.node (.leaf 0) (.leaf (-413592433144937593450)))) (.node (.node (.leaf 41955147921039172750) (.leaf 0)) (.node (.leaf (-23074361196431765404)) (.leaf 0))))
            (.node (.node (.node (.leaf 8503437175013399120) (.leaf (-211030571156141572616))) sdZero1) (.node (.node (.leaf 27043106049023359750) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 18869922703174721208) (.leaf (-60555039810431624122))) (.node (.leaf (-18545964241889002214)) (.leaf 0))) (.node (.node (.leaf (-38455901609561936)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-10569247570190892552)) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-37611880302041744346)) (.leaf 251536852383441254904)) (.node (.leaf (-67710585011282479222)) (.leaf 0))) (.node (.node (.leaf 32170321024656799186) (.leaf 103372918632305253116)) (.node (.leaf 34400099584272829988) (.leaf 0))))
            (.node (.node (.node (.leaf 21535422162894307118) (.leaf 0)) (.node (.leaf 31501130106762106592) (.leaf 0))) (.node (.node (.leaf 8033600577185742252) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node sdZero1 (.node (.leaf (-27358041996303913008)) (.leaf 0))) (.node (.node (.leaf 46923952366585413342) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 24733557952899319272) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 12043314761397451732) (.leaf 0)) (.node (.leaf 20803340896117012158) (.leaf 0))) (.node (.node (.leaf 16737698143182406058) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-18372795533190664100)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 21419624501748941698) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))))

def specDual7_c11 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 243949447534810865362) (.leaf 0))) (.node sdZero1 (.node (.leaf 147326246193278551070) (.leaf (-580486986429544041870)))))
            (.node (.node (.node (.leaf (-5626336684430262810)) (.leaf 30396553738535791811)) (.node (.leaf 6949948776388631840) (.leaf 0))) (.node (.node (.leaf 45581756448543949432) (.leaf 0)) (.node (.leaf (-12717156802432172348)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-8021093832930574764)) (.leaf 0)) (.node (.leaf (-30767959613200397170)) (.leaf (-490140399961356854507)))) (.node (.node (.leaf 2981715766367165410) (.leaf 0)) (.node (.leaf 9718842658558605396) (.leaf 0))))
            (.node (.node (.node (.leaf (-64507239985153001588)) (.leaf 228622315740606135067)) (.node (.leaf (-46731420712138918760)) (.leaf 0))) (.node (.node (.leaf (-27033373359135777148)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 15609054335710498284) (.leaf (-277142043114060355136))) sdZero1) (.node (.node (.leaf 10508665323082269372) (.leaf (-223245825255632665450))) (.node (.leaf 3867270899001426390) (.leaf 0))))
            (.node (.node (.node (.leaf 4972832795266618776) (.leaf 0)) (.node (.leaf 41835092829967589968) (.leaf 0))) (.node (.node (.leaf 35406167421567488754) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 38811490928484080550) (.leaf (-177369734170273893604))) (.node (.leaf 12131348012065974952) (.leaf 0))) (.node (.node (.leaf (-7696686980844921574)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 25760560451467117882) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 57676677204300203816) (.leaf 0)) (.node (.leaf 4062866834751174372) (.leaf (-972362581908971857092)))) (.node (.node (.leaf 56201039463610037214) (.leaf (-57378781607074913756))) (.node (.leaf (-32322875415662663884)) (.leaf 0))))
            (.node (.node sdZero1 (.node (.leaf (-30315789068647135364)) (.leaf 0))) (.node (.node (.leaf 11295993829280710050) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node sdZero1 (.node (.leaf 11330268412559014354) (.leaf 0))) (.node (.node (.leaf 10734713490708912986) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 4967151823196273330) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 38267946689193132106) (.leaf 0)) (.node (.leaf (-12040679075738590486)) (.leaf 0))) (.node (.node (.leaf 5514511400342374756) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 614060539600146802) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 56092802345756883764) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-50972405066968308170)) (.leaf 0)) sdZero1) (.node (.node (.leaf (-34333427399583982712)) (.leaf (-201911167576091228880))) (.node (.leaf 33278036766110769980) (.leaf 0))))
            (.node (.node (.node (.leaf 32547236321400039456) (.leaf (-58499861698691787526))) (.node (.leaf (-25112643265570073276)) (.leaf 0))) (.node (.node (.leaf (-5412962400911521476)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 11536714492301163348) (.leaf 233326104969451957888)) (.node (.leaf 49334524686166539000) (.leaf 0))) (.node (.node (.leaf (-21806565022773681186)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 16530870288605359568) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-24877619954865938250)) (.leaf 0)) (.node (.leaf (-2654464864328913424)) (.leaf 0))) (.node (.node (.leaf (-17360056976277796660)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 32431994282294781144) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-50370157065250563730)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-41285075163466733382)) (.leaf (-390241553650412839604))) (.node (.leaf 8213464850749871988) (.leaf 0))) (.node (.node (.leaf (-57074184887784426834)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 1756643217579307960) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 19638192243496846028) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-14156811008363609832)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

def specDual7_c12 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 62887970072492731540) (.leaf (-412131585353512949168)))) (.node sdZero1 (.node (.leaf 249125798042925898386) (.leaf (-303156417071766152316)))))
            (.node (.node (.node (.leaf 208736193665776705082) (.leaf 103763160268098038331)) (.node (.leaf (-102878479004749007574)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-155767568202137421328))) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 17430198217440762338) (.leaf 0)) (.node (.leaf 219075312835276700776) (.leaf 213354122424030754809))) (.node (.node (.leaf (-15534044017020991730)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 35700425181505718946) (.leaf 5543707260811101363)) sdZero1) (.node (.node (.leaf 121076438371616575550) (.leaf 0)) (.node (.leaf (-73422380796255003802)) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 586823374907193161428)) (.node (.leaf 98861839532159487030) (.leaf 0))) (.node (.node (.leaf (-50299971960626041748)) (.leaf 0)) (.node (.leaf (-161084806948291455876)) (.leaf 294264535364432504140))))
            (.node (.node (.node (.leaf 9734465107279003648) (.leaf 0)) (.node (.leaf (-97859024191537804018)) (.leaf 206279445297293658176))) (.node (.node (.leaf (-27129211413335550924)) (.leaf 114306814828481048738)) (.node (.leaf (-185384214423647231636)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-3594682049229589306)) (.leaf 608587050238560528156)) sdZero1) (.node sdZero1 (.node (.leaf 116361327251443537032) (.leaf 0))))
            (.node (.node (.node (.leaf 23744565073717301870) (.leaf (-533061877987269383424))) (.node (.leaf 264915948003870195138) (.leaf 0))) (.node (.node (.leaf (-16380120547910826754)) (.leaf 0)) sdZero1)))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 60350377813915560616) (.leaf 253253792268868422568)) (.node (.leaf 51373970836114925708) (.leaf 0))) (.node (.node (.leaf 2288377809063775612) (.leaf 14784605675672639490)) (.node (.leaf (-27026247916477417542)) (.leaf 0))))
            (.node (.node (.node (.leaf 23632389030497439446) (.leaf 359990104115605998942)) (.node (.leaf (-28874776988942608376)) (.leaf 0))) (.node (.node (.leaf (-4171480018387255916)) (.leaf (-43976439935998163564))) (.node (.leaf 43772491256828242076) (.leaf 0)))))
          (.node
            (.node (.node sdZero1 (.node (.leaf 33154307759977460704) (.leaf 236443519072634392434))) (.node (.node (.leaf 0) (.leaf 43889686014389146220)) (.node (.leaf (-66533552403220612448)) (.leaf 0))))
            (.node (.node (.node (.leaf (-18851594289789011044)) (.leaf 125013206878830616144)) (.node (.leaf (-88781001992055196748)) (.leaf 0))) (.node (.node (.leaf 31494953969621322048) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 10910941291893737214) (.leaf 0)) (.node (.leaf 0) (.leaf 435795806396611388250))) (.node (.node (.leaf (-10431260028420379080)) (.leaf (-153987757916938974554))) (.node (.leaf (-13365226826950420638)) (.leaf 0))))
            (.node (.node (.node (.leaf (-46397813322471483778)) (.leaf (-127064067794715209988))) (.node (.leaf 61440841063886708320) (.leaf 0))) (.node (.node (.leaf 55027017313320500692) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-81631328277180514670)) (.leaf 0)) (.node (.leaf 13651686954993412360) (.leaf 0))) (.node (.node (.leaf (-43092340730022936990)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-33388505501730214246)) (.leaf 0)) sdZero1) sdZero2)))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-125997091444565589702))) (.node (.leaf 36473569467070578196) (.leaf 0))) (.node (.node (.leaf 27914319970195773150) (.leaf 0)) (.node (.leaf (-46880549262187981876)) (.leaf 0))))
            (.node (.node sdZero1 (.node (.leaf 7317821612580238400) (.leaf 82831009130140490250))) (.node (.node (.leaf 8352923845717913494) (.leaf 0)) (.node (.leaf (-14711514174663935472)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-20261078809922556428)) (.leaf (-209943882436979353036))) (.node (.leaf 4489169782380210628) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 107809708010506098856)) (.node (.leaf (-16606638587525287916)) (.leaf 0))))
            (.node (.node sdZero1 (.node (.leaf (-19956991610335701776)) (.leaf 0))) (.node (.node (.leaf (-8664236676077018796)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-27821810108795892320)) (.leaf 0)) (.node (.leaf 0) (.leaf (-435884173468956660672)))) (.node (.node (.leaf (-3412152161728075098)) (.leaf 0)) (.node (.leaf (-43184273022310228768)) (.leaf 0))))
            (.node (.node (.node (.leaf (-24472231730766958638)) (.leaf (-180004923577415741000))) (.node (.leaf 12313417006595469512) (.leaf 0))) (.node (.node (.leaf 7895620598736656154) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-15912599245014997392)) (.leaf 0)) (.node (.leaf 8189891478113009840) (.leaf 0))) (.node (.node (.leaf (-13497479823508377998)) (.leaf 0)) sdZero1))
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 80648195308889856764) (.leaf 0)) (.node (.leaf 31891438113985297060) (.leaf (-1070825153273322569618)))) (.node (.node (.leaf 19509237119998850198) (.leaf 5006227330960585344)) (.node (.leaf 7202218903662890004) (.leaf 0))))
            (.node (.node sdZero1 (.node (.leaf 600250714578920544) (.leaf 0))) (.node (.node (.leaf (-10974562980120492668)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 2039982065487701774) (.leaf 171251751719374335096)) sdZero1) (.node (.node (.leaf (-1382369401584057462)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-44482121071318012866)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 24053903282441237638) (.leaf (-484269535451351460680))) (.node (.leaf (-8444430060771637164)) (.leaf 0))) (.node (.node (.leaf 18574228994831290470) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 46149964573905968732) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 40716336838335980656) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))))

def specDual7_c13 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-90811857116231356584)) (.leaf (-1197463422354512830982))) (.node (.leaf 13570650609495458976) (.leaf 0))) (.node sdZero1 (.node (.leaf (-2424031138560534684)) (.leaf (-384837669830331840640)))))
            (.node (.node (.node (.leaf (-21195937933459258338)) (.leaf 0)) (.node (.leaf (-79457230928914779852)) (.leaf 111301392246367824498))) (.node (.node (.leaf 23812757420311332804) (.leaf 0)) (.node (.leaf 8298219411872944200) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-206874782872929623024))) (.node (.leaf (-43289589927576366476)) (.leaf 0))) (.node (.node (.leaf 10998658109517020376) (.leaf 53996363520464787988)) (.node (.leaf (-21470813415256504884)) (.leaf 0))))
            (.node (.node (.node (.leaf (-12942009991699396654)) (.leaf 0)) (.node (.leaf 90163933024543829000) (.leaf 0))) (.node (.node (.leaf (-22949510213515288492)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 18937938071218730888) (.leaf 0)) (.node (.leaf (-29085771617199844672)) (.leaf 0))) (.node (.node (.leaf (-9550620576495704452)) (.leaf 0)) (.node (.leaf (-2303184518474513896)) (.leaf 0))))
            (.node (.node (.node (.leaf (-13278713845732896632)) (.leaf (-131643252377833576124))) sdZero1) (.node (.node (.leaf (-6513223252757907228)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 41100161063301635988) (.leaf 0)) (.node (.leaf (-11726588672805172700)) (.leaf 0))) (.node (.node (.leaf 6283529081223446716) (.leaf 0)) sdZero1))
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-72582423921820883406)) (.leaf 346399873691289525018)) (.node (.leaf 86214839223295457104) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 289720581583478160692)) (.node (.leaf 22520394834440438100) (.leaf 0))))
            (.node (.node (.node (.leaf (-6460468831626352272)) (.leaf (-435472738404420476604))) (.node (.leaf 42042185809791832808) (.leaf 0))) (.node (.node (.leaf 4949296147396829192) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-24389338717951831452)) (.leaf (-153911926788221431676))) (.node (.leaf 38679887508840881304) (.leaf 0))) (.node (.node (.leaf 3523165336742478740) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-14656708645717517322)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-31902830823112448822)) (.leaf 284305625537611367052)) (.node (.leaf 22904341965115625544) (.leaf 0))) (.node (.node (.leaf 4154729442225285500) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-21398072031462528930)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 9274140433604895932) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-213046253612706768)) (.leaf 0)) (.node (.leaf (-249675558896780215340)) (.leaf (-633503888947975481898)))) (.node (.node (.leaf 23153240750517451920) (.leaf 239333664815000684880)) (.node (.leaf 32959355696516243892) (.leaf 0))))
            (.node (.node (.node (.leaf (-10068793181167714754)) (.leaf 5086475513109012402)) (.node (.leaf (-16779180510810299772)) (.leaf 0))) (.node (.node (.leaf (-3510229025778741788)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-55336006314730816026)) (.leaf 0)) (.node (.leaf 19256412000034771948) (.leaf 0))) (.node (.node (.leaf (-22253289755375132)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-12237087199946653828)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-15478434516651732838)) (.leaf 0)) (.node (.leaf (-3727970568284541904)) (.leaf 0))) (.node (.node (.leaf (-709411669489510568)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-13257032401463623734)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 4578163790524519272) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 57974440080738801766) (.leaf 1067867105854645645790)) (.node (.leaf (-72051584178902888432)) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-4237620828827425744)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-52243226215825661626)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        sdZero5)))

def specDual7_c14 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-11264835863519818950)) (.leaf 236819987544255886342)) (.node (.leaf (-272674443523944864610)) (.leaf 0))) (.node (.node (.leaf (-35472519058752548724)) (.leaf 0)) (.node (.leaf 210498859020534564070) (.leaf (-201390514242334617770)))))
            (.node (.node (.node (.leaf 90788927670699323010) (.leaf 38846919650128309329)) (.node (.leaf (-132871062992243914256)) (.leaf 0))) (.node (.node (.leaf (-14526220593030529180)) (.leaf 0)) (.node (.leaf (-38889453038485867884)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 1322711010165002716) (.leaf 0)) (.node (.leaf 22831202560190812248) (.leaf 332508194634134708479))) (.node (.node (.leaf (-14275857778933058374)) (.leaf (-395192421580718112482))) (.node (.leaf 40941748556342854806) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf (-527588332908020244697))) sdZero1) (.node (.node (.leaf 27538686578667088672) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-11387517926579916366)) (.leaf 0)) (.node (.leaf 14102393853129611920) (.leaf 314866271729377551742))) (.node (.node (.leaf (-21288815714739675370)) (.leaf 161335744663605120078)) (.node (.leaf 35424392077462319872) (.leaf 0))))
            (.node (.node (.node (.leaf 27827245836463675716) (.leaf 149828541336736970578)) (.node (.leaf 2062564272723577040) (.leaf 0))) (.node (.node (.leaf 2077095993947577288) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-785790818623513180)) (.leaf 0)) (.node (.leaf (-33649580600800601202)) (.leaf 0))) (.node (.node (.leaf (-4947188720337422626)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 42328565735717425744) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-47410452226122442652)) (.leaf 0)) (.node (.leaf (-77334458685369276718)) (.leaf (-205723062708558917276)))) (.node (.node (.leaf (-20664521849346759394)) (.leaf 0)) (.node (.leaf 32393701284633935532) (.leaf 0))))
            (.node (.node (.node (.leaf (-6617031587957727474)) (.leaf 58841002384993873010)) (.node (.leaf (-13685663212482538452)) (.leaf 0))) (.node (.node (.leaf (-560164034003376796)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-70485530486573379100)) (.leaf (-282072740018784272374))) (.node (.leaf 24315611496007790172) (.leaf 0))) (.node (.node (.leaf (-17818639345920808304)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-44762529648856660402)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-57470425613397721990)) (.leaf 0)) (.node (.leaf (-3974924573435010086)) (.leaf 0))) (.node (.node (.leaf (-9373720102513799856)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-40828226894976082478)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-21966645413660337214)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 51925115781221312534) (.leaf 0)) sdZero1) (.node (.node (.leaf 6232773524578333466) (.leaf 241954354891730966620)) (.node (.leaf 28223059449102879308) (.leaf 0))))
            (.node (.node (.node (.leaf (-28731832352654954886)) (.leaf 0)) (.node (.leaf 4744972605662928636) (.leaf 0))) (.node (.node (.leaf 26275201635447301184) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 9578551395354746100)) (.node (.leaf 28961609486870914652) (.leaf 0))) (.node (.node (.leaf (-13294739823878921756)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-693782718168035162)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-24993315156353346572)) (.leaf 317263476244290879104)) (.node (.leaf (-24475849856992753052)) (.leaf 0))) (.node (.node (.leaf (-12985034412973241224)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 2986486178048352634) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-4497001339440356478)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-9845352139218505412)) (.leaf (-326860090845940951152))) (.node (.leaf 61408294570275350268) (.leaf 0))) (.node (.node (.leaf (-8548842537928186074)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 4788096997511603194) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 23756588759009774796) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 17524966782694479584) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

def specDual7_c15 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-49301877782547193308)) (.leaf 0)) (.node (.leaf (-54116059844357796560)) (.leaf (-387269471714621501436)))) (.node (.node (.leaf (-41177653925661394836)) (.leaf (-74211728015186344632))) (.node (.leaf 20710437017333712680) (.leaf 0))))
            (.node (.node (.node (.leaf 6544188078399893360) (.leaf (-167583199370400315648))) (.node (.leaf (-9175525267476636784)) (.leaf 0))) (.node (.node (.leaf (-54469363302442169064)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 20160995720601947732) (.leaf (-172469400316678404360))) (.node (.leaf 31710669082822258712) (.leaf 0))) (.node (.node (.leaf (-10466986466271186456)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-12151255015050038640)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-20771319841696272448)) (.leaf 0)) (.node (.leaf 38243772655268379852) (.leaf 0))) (.node (.node (.leaf (-5123222762064854608)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-407844263557892336)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-17346861282318752592)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 701959047105426844) (.leaf (-311885249051013110532))) (.node (.leaf (-83921071202478443676)) (.leaf 0))) (.node (.node (.leaf (-7057641638654680080)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-10263825070069503096)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 33646982417160052836) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-10645333580395543156)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-28075851302640452508)) (.leaf 0)) (.node (.leaf 117026429940462981880) (.leaf 0))) (.node (.node (.leaf (-77275240578996695608)) (.leaf 0)) sdZero1))
            sdZero3)
          (.node
            (.node (.node (.node (.leaf (-2975480890003643844)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-10716866675510469064)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-1340450160348929376)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)))

def specDual7_c16 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 4) (.leaf 0)) (.node (.leaf 162412859170380641420) (.leaf (-955830401122196963564)))) (.node (.node (.leaf 70236941376240410170) (.leaf 0)) (.node (.leaf (-359324822267930318458)) (.leaf 0))))
            (.node (.node sdZero1 (.node (.leaf (-23485048661700421254)) (.leaf 288299858157568798936))) (.node (.node (.leaf 8132245727569324442) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-69065656210886359696)) (.leaf 19062485707980809995)) sdZero1) (.node (.node (.leaf 115464485529169260396) (.leaf 436499888806564420789)) (.node (.leaf (-142764413759781844080)) (.leaf 0))))
            (.node (.node (.node (.leaf (-28200803468668938284)) (.leaf 0)) (.node (.leaf 341942702503246671675) (.leaf 0))) (.node sdZero1 (.node (.leaf 44789391935852464929) (.leaf (-462771513851065950418)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-90725408364495626932)) (.leaf 0)) (.node (.leaf (-3937843275773564794)) (.leaf (-84984785961793227329)))) (.node (.node (.leaf 26688063000756158696) (.leaf 319862870720457003170)) sdZero1))
            (.node (.node sdZero1 (.node (.leaf 153361974204917783248) (.leaf (-240178542516514747494)))) (.node (.node (.leaf (-30904495549224007296)) (.leaf 196903561912243105075)) (.node (.leaf 119172299998944039170) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-46742046546226758628)) (.leaf 0)) (.node (.leaf 33383874003689388500) (.leaf 0))) (.node (.node (.leaf 41590084504262429786) (.leaf 57112802411912046479)) (.node (.leaf 10516925031775117256) (.leaf 0))))
            (.node (.node (.node (.leaf (-28629059713905578608)) (.leaf 0)) (.node (.leaf (-155892750132008874754)) (.leaf 55584669807220759459))) (.node (.node (.leaf (-121203790314377081722)) (.leaf 0)) (.node (.leaf 133486200157686326142) (.leaf 0)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 91188372767643910952) (.leaf 483634548393396341364)) (.node (.leaf 129720401343167773748) (.leaf 0))) (.node sdZero1 (.node (.leaf 0) (.leaf (-361453064372476371328)))))
            (.node (.node (.node (.leaf (-30144946665700547724)) (.leaf 0)) (.node (.leaf 0) (.leaf (-17123573481661800732)))) (.node (.node (.leaf (-32887379277448087628)) (.leaf 0)) (.node (.leaf (-56392538157954897344)) (.leaf 260218931479115470656)))))
          (.node
            (.node (.node (.node (.leaf 51149124543530810708) (.leaf 182908318394953985312)) (.node (.leaf 80321543366666338922) (.leaf 0))) (.node (.node (.leaf (-134569879381655843866)) (.leaf (-246787173082099917716))) (.node (.leaf (-1414966291980358756)) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf (-238028726128342252176))) (.node (.leaf 25349051717898394838) (.leaf 0))) (.node (.node (.leaf (-12889826669803304346)) (.leaf 0)) (.node (.leaf (-187256556113244891144)) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-31750054492241273024)) (.leaf 0)) (.node (.leaf 24732591289211225580) (.leaf (-740040208339428041992)))) (.node (.node (.leaf (-32417377166461256302)) (.leaf (-151139287739795938184))) (.node (.leaf 4943834122162790936) (.leaf 0))))
            (.node (.node (.node (.leaf (-53731822265560410662)) (.leaf 0)) (.node (.leaf 78415085845189723220) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 441535418986646191588)) sdZero1)))
          (.node
            (.node (.node sdZero1 (.node (.leaf (-39799123773998567606)) (.leaf 277914589307416976740))) (.node sdZero1 (.node (.leaf 132520101525290220052) (.leaf 0))))
            (.node (.node (.node (.leaf 35780249412466634878) (.leaf 43394331331160480772)) (.node (.leaf (-78698142753507095782)) (.leaf 0))) (.node (.node (.leaf 141497900607712366662) (.leaf 0)) sdZero1))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-75951974764165249968)) (.leaf 0)) (.node (.leaf 248094653571388620800) (.leaf (-257060528956293249692)))) (.node (.node (.leaf (-34153979208513523908)) (.leaf 247347710865144907936)) (.node (.leaf (-230526652056362189776)) (.leaf 0))))
            (.node (.node (.node (.leaf (-51664255717174972656)) (.leaf 22310400256120181712)) (.node (.leaf 39311070842089219264) (.leaf 0))) (.node (.node (.leaf 90756633321432126240) (.leaf 319661576025987076744)) (.node (.leaf (-89047685440367754776)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 67388815174954552740) (.leaf 0)) sdZero1) (.node (.node (.leaf 12405844220220358772) (.leaf 0)) (.node (.leaf 33176783245992061784) (.leaf 0))))
            (.node (.node (.node (.leaf 49574811525156690872) (.leaf 0)) (.node (.leaf 45024482767332742224) (.leaf 222496410154388528776))) (.node (.node (.leaf (-897813740854665120)) (.leaf (-5949350619657563008))) (.node (.leaf (-51418871406759723568)) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-34548157750591664940)) (.leaf (-12380925755915252928))) (.node (.leaf 140331098932066597028) (.leaf 0))) (.node (.node (.leaf (-70832047354598317048)) (.leaf 0)) (.node (.leaf (-88001322074925484680)) (.leaf (-11972226025225622784)))))
            (.node (.node (.node (.leaf 31443582537375876560) (.leaf 0)) (.node (.leaf (-76967373192034468524)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 26872853281773434000)) (.node (.leaf (-174984729214204477256)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-14702075558937674912)) (.leaf (-392692965992851613272))) (.node (.leaf 16251866953458058116) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-344834394284529803536))) (.node (.leaf (-72550518886176008464)) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf 147538625995541798328)) (.node (.leaf 41933504376234194236) (.leaf 0))) (.node (.node (.leaf (-191584578005288259360)) (.leaf 0)) sdZero1)))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-90791809212502129852)) (.leaf 0)) (.node (.leaf (-34316365324868618772)) (.leaf (-62027667058858572760)))) (.node (.node (.leaf 29153996413038045960) (.leaf 3329420268386744920)) sdZero1))
            (.node (.node sdZero1 (.node (.leaf 96168858900616536924) (.leaf (-195712020490776042136)))) (.node sdZero1 (.node (.leaf (-36345641724931138928)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-157738681150612087704)) (.leaf 0)) (.node (.leaf (-45051856000701540052)) (.leaf 36837070499662405920))) (.node (.node (.leaf (-159832504357657368504)) (.leaf 0)) (.node (.leaf 38084540098016218560) (.leaf 0))))
            (.node (.node (.node (.leaf (-1684648317832313272)) (.leaf (-416988805341063723736))) (.node (.leaf 57345214676291940620) (.leaf 0))) (.node (.node (.leaf 8003645008349306920) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 79264929270769155156) (.leaf (-432786350550849934016))) (.node (.leaf (-54614637962753753424)) (.leaf 0))) (.node (.node (.leaf 72371466871872238800) (.leaf (-70389342219746129928))) (.node (.leaf 62737426929763797920) (.leaf 0))))
            (.node (.node (.node (.leaf (-111772538535143370520)) (.leaf 243851405930560704072)) (.node (.leaf 29338680921744211096) (.leaf 0))) (.node (.node (.leaf (-152572905918996273504)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 98332681082535697640) (.leaf 0)) (.node (.leaf 1582210979865719328) (.leaf 0))) (.node (.node (.leaf 161787377231051593200) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 24809407538384802064) (.leaf 0)) sdZero1) sdZero2))))))

def specDual7_c17 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-32661453941606068420)) (.leaf 0)) (.node (.leaf (-58010531729613653964)) (.leaf (-184757600029754487084)))) (.node (.node (.leaf (-91214581577874323240)) (.leaf 0)) (.node (.leaf (-39331376756754331448)) (.leaf (-312107404615796392608)))))
            (.node (.node (.node (.leaf 12311430354488131548) (.leaf 0)) (.node (.leaf 44472158463871653976) (.leaf 19193614686746119776))) (.node (.node (.leaf (-11896468324252972764)) (.leaf 0)) (.node (.leaf (-54701424211856605852)) (.leaf 441753409233732769912)))))
          (.node
            (.node (.node (.node (.leaf (-45642067175204550608)) (.leaf 0)) (.node (.leaf (-41724698701131523304)) (.leaf 58792018816205478896))) (.node (.node (.leaf (-7573665437114930952)) (.leaf 0)) (.node (.leaf 16540665669419308060) (.leaf (-222488902576737405448)))))
            (.node (.node (.node (.leaf 74127116719448837720) (.leaf 0)) (.node (.leaf (-20156263687460099604)) (.leaf (-338100515091722204424)))) (.node sdZero1 (.node (.leaf (-24419358104288558688)) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 61193508308326998776) (.leaf (-164491190377480923880))) (.node (.leaf (-2926737487006375288)) (.leaf 0))) (.node sdZero1 (.node (.leaf (-7509273683608308448)) (.leaf 0))))
            (.node (.node (.node (.leaf 1810259631528948564) (.leaf 150984048327565683408)) (.node (.leaf (-64745279631676101836)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-300719597926663995088))) (.node (.leaf (-11446397015343200180)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-6210948551427556924)) (.leaf 0)) (.node (.leaf 8850597237754336484) (.leaf 49301801431035061672))) (.node sdZero1 (.node (.leaf (-71754124583579661852)) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf 155021840038182880424)) (.node (.leaf (-36784244054899979040)) (.leaf 0))) (.node (.node (.leaf (-16494664979712283764)) (.leaf 0)) sdZero1)))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-125153271780728004656))) (.node (.leaf (-49894182142209376520)) (.leaf 0))) (.node (.node (.leaf (-38389316707720987880)) (.leaf 0)) (.node (.leaf (-12304281123027062016)) (.leaf 49803691467077361792))))
            (.node (.node (.node (.leaf 2291976867874751432) (.leaf 87816420850494459792)) (.node (.leaf (-8926598805567402216)) (.leaf 0))) (.node (.node (.leaf 50303069986723607468) (.leaf 0)) (.node (.leaf 2936373633796679800) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 87877769899416135104) (.leaf 0)) (.node (.leaf (-35328553013505357456)) (.leaf 0))) (.node (.node (.leaf 79375287949797670180) (.leaf 0)) (.node (.leaf (-5744547860777514696)) (.leaf 0))))
            (.node (.node (.node (.leaf 59847414123422973728) (.leaf 305939515006140667448)) (.node (.leaf 30184640813282297248) (.leaf 0))) (.node (.node (.leaf 72732161663799224340) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-27045839791680582156)) (.leaf (-171954094822197301632))) sdZero1) (.node (.node (.leaf 21832847781257754112) (.leaf (-71296341912824455472))) (.node (.leaf (-8922795537980732368)) (.leaf 0))))
            (.node (.node (.node (.leaf 16183498301128705044) (.leaf (-69352725819997240352))) (.node (.leaf 16042235556497964680) (.leaf 0))) (.node (.node (.leaf 5324256676261636764) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-21559936745718690112)) (.leaf (-256922571340977323160))) (.node (.leaf 36224667988031535056) (.leaf 0))) (.node (.node (.leaf 53848520300939557768) (.leaf 0)) sdZero1))
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-5887995849940121440)) (.leaf 0)) (.node (.leaf 72726306383777723688) (.leaf (-27769120519207041220)))) (.node (.node (.leaf (-173732938524866959536)) (.leaf 0)) (.node (.leaf (-22358228602757442832)) (.leaf 299345952707328120216))))
            (.node (.node (.node (.leaf (-27967913054000473240)) (.leaf (-263268411951486255176))) (.node (.leaf (-21562828662561970856)) (.leaf 0))) (.node (.node (.leaf 40975355859727181428) (.leaf 0)) (.node (.leaf (-19444976725577068944)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-71991136847048795536)) (.leaf 3725220726776491032)) (.node (.leaf (-20583903543045963000)) (.leaf 0))) (.node (.node (.leaf (-30955108067834300604)) (.leaf 236819643902189190696)) (.node (.leaf (-10718419898711499272)) (.leaf 0))))
            (.node (.node (.node (.leaf (-6904224499104684956)) (.leaf (-9056224099847157784))) (.node (.leaf 15331928409353432712) (.leaf 0))) (.node (.node (.leaf (-61083920989265528576)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-30096598956991487612)) (.leaf 53085712532292551952)) (.node (.leaf 10706361143365526936) (.leaf 0))) (.node (.node (.leaf (-66763727958195002744)) (.leaf (-174581100301377563424))) (.node (.leaf (-1914474254193587016)) (.leaf 0))))
            (.node (.node (.node (.leaf 9465067342151120824) (.leaf 0)) (.node (.leaf (-30256444845088137016)) (.leaf 0))) (.node (.node (.leaf (-29870135343471336744)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 15374024184986531320) (.leaf 0)) (.node (.leaf (-29242038489828317816)) (.leaf 0))) (.node (.node (.leaf 28241796149569149920) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 27312043390368960608) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-3656559285749681124)) (.leaf (-119752571661078780720))) sdZero1) (.node sdZero1 (.node (.leaf 36636285391410557896) (.leaf 0))))
            (.node (.node (.node (.leaf 7603066720345439944) (.leaf (-9595950511853374008))) (.node (.leaf (-22569681035876759704)) (.leaf 0))) (.node (.node (.leaf (-14355759888520036848)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-8430123959519308168)) (.leaf 46322976748120911960)) (.node (.leaf (-20055744049072863792)) (.leaf 0))) (.node (.node (.leaf (-95016959002586614760)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 42542322362227600216) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 70286677941515936092) (.leaf 0)) (.node (.leaf 57855392003360761192) (.leaf 0))) (.node (.node (.leaf 64064742294912408456) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-18554555122975277904)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-40831518614293143616)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))))

def specDual7_c18 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 1223488367639872768) (.leaf 0))) (.node (.node (.leaf 2549089172640914084) (.leaf 643879751177277540662)) (.node (.leaf (-23052691617561391688)) (.leaf 0))))
            (.node (.node (.node (.leaf 36457022155948572416) (.leaf 288413888427825324664)) (.node (.leaf (-5412261861724092168)) (.leaf 0))) (.node (.node (.leaf (-17605874730252460964)) (.leaf (-635370378366053821228))) (.node (.leaf (-32370993619102260120)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-149310100277845205884)) (.leaf 0)) (.node (.leaf 30133433362912938368) (.leaf 0))) (.node (.node (.leaf (-58404042050713076752)) (.leaf 0)) (.node (.leaf (-6462792942688729784)) (.leaf 174856874800211024896))))
            (.node (.node (.node (.leaf 35235762001453300444) (.leaf (-96212604210975817202))) sdZero1) (.node (.node (.leaf 23401037202512629840) (.leaf 28759114789641602878)) sdZero1))))
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 2145831432451081536) (.leaf 299927974422469460828))) (.node (.node (.leaf (-59323101655652723600)) (.leaf (-258110460395939610888))) (.node (.leaf 9282985043502582536) (.leaf 0))))
            (.node (.node (.node (.leaf (-10415708170046146896)) (.leaf 0)) (.node (.leaf 10527595310075020440) (.leaf (-27046165772887805392)))) (.node (.node (.leaf 47377695516513872592) (.leaf 337894921457847827040)) (.node (.leaf (-14275084163511967520)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 1814244805468299208) (.leaf (-73069492403980187712))) (.node (.leaf (-34596118513257886832)) (.leaf 0))) (.node (.node (.leaf 16616102836977112624) (.leaf 0)) (.node (.leaf (-48456299058813638592)) (.leaf 0))))
            (.node (.node (.node (.leaf (-46318388420849249672)) (.leaf (-135320693957854662392))) (.node (.leaf (-3382100457550731088)) (.leaf 0))) (.node (.node (.leaf 13789914557978500112) (.leaf 0)) sdZero1)))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-21712137204061069304)) (.leaf 0)) (.node (.leaf 869624473032152) (.leaf 324931651175830365112))) (.node sdZero1 (.node (.leaf (-19078769119636831224)) (.leaf 0))))
            (.node (.node (.node (.leaf (-21172833944838706736)) (.leaf 0)) (.node (.leaf 1867132429494433664) (.leaf (-22395084653687683828)))) (.node (.node (.leaf 7492363967435560144) (.leaf 142385761131408561888)) sdZero1)))
          (.node
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf 315732991482608433196))) (.node (.node (.leaf (-42754003002764996048)) (.leaf 147314008517975426784)) (.node (.leaf 4163438623581114304) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf (-55767873618464960496))) (.node (.leaf 15222003658176120768) (.leaf 0))) (.node (.node (.leaf 19679637987707934816) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-18707603768974473296)) (.leaf 0)) (.node (.leaf 0) (.leaf (-408304114618841429352)))) (.node (.node (.leaf 0) (.leaf (-28232274381363865248))) sdZero1))
            (.node (.node (.node (.leaf 0) (.leaf (-105394574074246926064))) (.node (.leaf (-1980277732310977504)) (.leaf 0))) (.node (.node (.leaf (-57769281747317680824)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-48180775731489385736)) (.leaf (-23926071334581538448))) sdZero1) (.node (.node (.leaf (-4217186891795158504)) (.leaf 0)) sdZero1))
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-9193375952068028368)) (.leaf (-218460213907790825588))) sdZero1) (.node (.node (.leaf 19529225751921190340) (.leaf (-161334378937250531064))) (.node (.leaf (-16924777898875441152)) (.leaf 0))))
            (.node (.node (.node (.leaf 57971625043493883560) (.leaf 0)) (.node (.leaf 22094152963175872656) (.leaf 112474363514473268104))) (.node (.node (.leaf (-30040965154551893076)) (.leaf 56197756905315793040)) (.node (.leaf (-22726384023328820624)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 20517743222930464068) (.leaf 26500240003720590880)) (.node (.leaf 3835629206226637656) (.leaf 0))) (.node (.node (.leaf (-20021391811095520840)) (.leaf (-84773619097795875104))) (.node (.leaf 5943165070902787808) (.leaf 0))))
            (.node (.node (.node (.leaf (-16061816317713585204)) (.leaf (-8207844364105968608))) (.node (.leaf 13442277210854447264) (.leaf 0))) (.node (.node (.leaf 9852477832325326760) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 63150698162855252520) (.leaf 236468553440397038640)) (.node (.leaf (-18326198271035871032)) (.leaf 0))) (.node (.node (.leaf (-2819777475659054880)) (.leaf 0)) (.node (.leaf (-685328130077623160)) (.leaf 0))))
            (.node (.node (.node (.leaf 46134244774779455864) (.leaf 120506050743079726984)) (.node (.leaf 679970606073308376) (.leaf 0))) (.node (.node (.leaf (-15832553582240357168)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 21989202089995653456) (.leaf (-5245221823584773640))) (.node (.leaf (-10568116530285075616)) (.leaf 0))) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 34070160440207562152) (.leaf 91213790198146828784)) (.node (.leaf (-21526338022053271832)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-22116402095876012416))) sdZero1))
            (.node (.node (.node (.leaf 51206754927055215872) (.leaf (-110451014184206901600))) (.node (.leaf 9095010112268812648) (.leaf 0))) (.node (.node (.leaf (-28632200707222968936)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 55870872943256873616) (.leaf 0)) (.node (.leaf 8894458827279508648) (.leaf 0))) (.node (.node (.leaf (-12403072083058498496)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 10875073215201311224) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 48076604047026931872) (.leaf 0)) (.node (.leaf 35991028536688894040) (.leaf 0))) (.node (.node (.leaf 9548227306789032064) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-44712663600328851760)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-29487965505077763448)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))))

def specDual7_c19 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-155548350261828027404))) (.node (.leaf 38697586973635446216) (.leaf 0))) (.node (.node (.leaf (-121810984279854599528)) (.leaf 0)) (.node (.leaf (-28115220890960242240)) (.leaf (-35253204312207359920)))))
            (.node (.node (.node (.leaf 48538976920961252232) (.leaf 155187200454330395976)) (.node (.leaf (-18091905290222113656)) (.leaf 0))) (.node (.node (.leaf 20110992933234159408) (.leaf 148566174905180531648)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-43742980868064640264)) (.leaf 0)) (.node (.leaf 25337600462610158176) (.leaf (-57939095885994335672)))) (.node (.node (.leaf (-4692956619500980864)) (.leaf 45542640611058076016)) (.node (.leaf (-8514919136462998888)) (.leaf 0))))
            (.node (.node (.node (.leaf 20335955008443011608) (.leaf (-53330777206425971720))) (.node (.leaf (-6651183458581759800)) (.leaf 0))) (.node (.node (.leaf 50022017991890182720) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 24173539671551988304) (.leaf 638835853479353770048)) sdZero1) (.node (.node (.leaf (-6182683263284970448)) (.leaf 0)) (.node (.leaf (-6652561991543884640)) (.leaf 0))))
            (.node (.node (.node (.leaf 51217587339692726512) (.leaf 79211959246548863696)) (.node (.leaf 19274628274358240672) (.leaf 0))) (.node (.node (.leaf 5828387948127351632) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 28702805343143461680) (.leaf 0)) sdZero1) (.node (.node (.leaf (-9359887179888884832)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-20198969399270450928)) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 294080592257352205616)) (.node (.leaf 14234777502086972584) (.leaf 0))) (.node (.node (.leaf (-29575790541982428800)) (.leaf 0)) (.node (.leaf (-14419145458223932048)) (.leaf 0))))
            (.node (.node (.node (.leaf (-3898742950066262496)) (.leaf (-163539041789593046800))) (.node (.leaf 2674681858736043528) (.leaf 0))) (.node (.node (.leaf (-17123072330796776656)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-75097994823441888800))) (.node (.leaf 7151817070123005672) (.leaf 0))) (.node (.node (.leaf 3986284484917090120) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 7095183269975929160) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-11522665211710111336)) (.leaf 76839076916689594336)) (.node (.leaf (-44272422555688028248)) (.leaf 0))) (.node (.node (.leaf 15325318848922950856) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 4686844417382544000) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 2560385804899265760) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 5877301525181702512) (.leaf 0)) (.node (.leaf (-35643601993941681160)) (.leaf 438792586227092898588))) (.node (.node (.leaf (-138023690946994103336)) (.leaf (-207562505494052215008))) (.node (.leaf 43463152019801371984) (.leaf 0))))
            (.node (.node (.node (.leaf 14026618527471650072) (.leaf 0)) (.node (.leaf 36982048975261984560) (.leaf 0))) (.node (.node (.leaf 51174308669922125128) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-42135032892340320896)) (.leaf 15337471946567564464)) (.node (.leaf (-20187472572831689008)) (.leaf 0))) (.node (.node (.leaf 41869032625023189520) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-36672732913866534368)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-96431423907797885840)) (.leaf 175829281368532766624)) (.node (.leaf 14384676825163947928) (.leaf 0))) (.node (.node (.leaf (-29023717900024903544)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 9579165163078426184) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 15438277649447172224) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-84000668879015925472)) (.leaf (-67302893238690676784))) (.node (.leaf 24810196763978125824) (.leaf 0))) (.node (.node (.leaf (-30625949813665943912)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 32831052566218749592) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-15897072867434105616)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 13196676810303579296) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

def specDual7_c20 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 63049000582883303140) (.leaf 0)) sdZero1) (.node (.node (.leaf 0) (.leaf (-73907511904293379232))) (.node (.leaf (-152462498670170705836)) (.leaf 0))))
            (.node (.node (.node (.leaf 118742985230176473012) (.leaf (-23252732581985015114))) (.node (.leaf 75807457250566233352) (.leaf 0))) (.node (.node (.leaf (-99983750270065392204)) (.leaf 0)) (.node (.leaf 32490506264864269972) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-666384334505348668)) (.leaf 0)) (.node (.leaf 582141616719530848) (.leaf 0))) (.node (.node (.leaf 25549487116052437376) (.leaf 0)) (.node (.leaf 0) (.leaf (-267808416021588502156)))))
            (.node (.node (.node (.leaf 1598670261945341316) (.leaf 0)) (.node (.leaf (-72366489274313418016)) (.leaf (-175899357413780184622)))) (.node (.node (.leaf 29744340884163029024) (.leaf (-56993567411284849766))) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 66905943953710714392) (.leaf 0)) (.node (.leaf 17411093636966523236) (.leaf (-492089931541668015076)))) (.node sdZero1 (.node (.leaf (-38675793739413717552)) (.leaf 0))))
            (.node (.node (.node (.leaf 61378823342219035944) (.leaf 243486135929476187156)) (.node (.leaf (-5987655689585111168)) (.leaf 0))) (.node (.node (.leaf (-40492115672452637852)) (.leaf 187897569686726534180)) (.node (.leaf (-16729324931876526436)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 27730687444027555204) (.leaf 0)) (.node (.leaf 31069931422539707688) (.leaf 289030196200144825832))) (.node (.node (.leaf (-15972136030595019848)) (.leaf (-117364416954180576336))) (.node (.leaf (-36284546298308404476)) (.leaf 0))))
            (.node (.node (.node (.leaf (-28316494949964892684)) (.leaf 0)) (.node (.leaf (-44565665740658237508)) (.leaf 0))) (.node (.node (.leaf 32151895148707908416) (.leaf 0)) sdZero1)))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-18210634361539818272)) (.leaf (-780437071001112428412))) (.node (.leaf 46283030121118568056) (.leaf 0))) (.node (.node (.leaf 57895978347084849060) (.leaf (-56630278773615795480))) (.node (.leaf 14260010209391462260) (.leaf 0))))
            (.node (.node (.node (.leaf (-16051999149116839064)) (.leaf 0)) (.node (.leaf 0) (.leaf 203049095643363092492))) (.node (.node (.leaf 0) (.leaf 138362918148870328108)) (.node (.leaf 5906730333161067612) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 44739719752533697224) (.leaf 0)) (.node (.leaf 33719247017625319676) (.leaf 301990856639327830380))) (.node (.node (.leaf 0) (.leaf 26960539124444744084)) (.node (.leaf (-36649993902947642672)) (.leaf 0))))
            (.node (.node (.node (.leaf 21535562486560301704) (.leaf 328447632353052829148)) (.node (.leaf (-59478057119836996172)) (.leaf 0))) (.node (.node (.leaf 40646922068661684952) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 3636253622171263940) (.leaf 0)) (.node (.leaf (-8495119701284437528)) (.leaf 338413374910438137864))) (.node (.node (.leaf 0) (.leaf 60823182567052318248)) (.node (.leaf (-29782475323415289032)) (.leaf 0))))
            (.node (.node (.node (.leaf 8793444852092351268) (.leaf (-86972984159703665352))) (.node (.leaf (-33302871441475792456)) (.leaf 0))) (.node (.node (.leaf (-48102678344971227244)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node sdZero1 (.node (.leaf (-11639998590582137736)) (.leaf 0))) (.node (.node (.leaf (-46267736061361083464)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-27924848013998005992)) (.leaf 0)) sdZero1) sdZero2)))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 26674723264561383824) (.leaf (-484517879203902034816))) (.node (.leaf (-21957243585225198664)) (.leaf 0))) (.node (.node (.leaf 69157134049266226292) (.leaf 285857102411558223216)) (.node (.leaf (-79405764337792637856)) (.leaf 0))))
            (.node (.node (.node (.leaf (-8996744623955397672)) (.leaf 0)) (.node (.leaf 0) (.leaf (-44930749323733276640)))) (.node (.node (.leaf (-58599276810442049608)) (.leaf (-81103482577511091464))) (.node (.leaf (-21826014520193413904)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-31294470800202517524)) (.leaf (-397673682700445684344))) (.node (.leaf 5017544060789754560) (.leaf 0))) (.node (.node (.leaf (-52410816179254978132)) (.leaf 54784724870868293384)) (.node (.leaf (-32208541947618247128)) (.leaf 0))))
            (.node (.node (.node (.leaf (-15019303744067889872)) (.leaf 0)) (.node (.leaf (-54725605496989668904)) (.leaf 0))) (.node (.node (.leaf 3606666336708237112) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 4793053793214749940) (.leaf 408707718606511019752)) (.node (.leaf 55067545132621931496) (.leaf 0))) (.node (.node (.leaf (-8620006273581035416)) (.leaf (-154625903869620711208))) (.node (.leaf (-38427508992210173576)) (.leaf 0))))
            (.node (.node (.node (.leaf (-47050330483933965888)) (.leaf 141432983139024172536)) (.node (.leaf (-33188461208962975336)) (.leaf 0))) (.node (.node (.leaf 32032359825517997632) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 20253654229703245864) (.leaf (-340464145109055900248))) (.node (.leaf 633219926853057144) (.leaf 0))) (.node (.node (.leaf (-65515280721520480304)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-23651486484306503040)) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 34371326608938601436) (.leaf 0)) (.node (.leaf (-59631300922922071112)) (.leaf 140311155838796607208))) (.node (.node (.leaf 17402303158314816936) (.leaf (-301282813586277441120))) sdZero1))
            (.node (.node (.node (.leaf (-34301401922865005904)) (.leaf (-80757184532045611728))) (.node (.leaf 41063841106974246032) (.leaf 0))) (.node (.node (.leaf 24960388420868019752) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-1156329212632766600)) (.leaf (-96508055745624329800))) (.node (.leaf 10973701409023728328) (.leaf 0))) (.node (.node (.leaf 40891245585558315200) (.leaf 0)) sdZero1))
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 26380347924576994932) (.leaf 110591504067993962528)) (.node (.leaf (-32556122019433315816)) (.leaf 0))) (.node (.node (.leaf 41287841858193345632) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 10482073078563777712) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 889018307493243880) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))))

def specDual7_c21 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 94338985315008526900) (.leaf 0)) (.node (.leaf 35879779109987109092) (.leaf (-367425097513718494184)))) (.node (.node (.leaf 34289975722237986168) (.leaf (-377996196767934117168))) sdZero1))
            (.node (.node (.node (.leaf 0) (.leaf (-11643823125342374344))) (.node (.leaf 35472333101554458140) (.leaf 0))) (.node (.node (.leaf 94495651478029667456) (.leaf 69196933525438847952)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 25008717106350538956) (.leaf 0)) (.node (.leaf (-39416875340779552276)) (.leaf (-184148858099756603272)))) (.node (.node (.leaf 62993760675874759316) (.leaf 84509018766611109456)) (.node (.leaf 12422303113585114952) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf 22590309703651526728)) (.node (.leaf (-44279631020445012748)) (.leaf 0))) (.node (.node (.leaf 2842491937961943352) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-24516864986843736556)) (.leaf 194961181438066105248)) (.node (.leaf 3060929980225023720) (.leaf 0))) (.node (.node (.leaf 4960456788607739588) (.leaf 0)) (.node (.leaf (-23628449207171266152)) (.leaf 0))))
            (.node (.node (.node (.leaf 17603229459579607364) (.leaf 123204554148952606232)) (.node (.leaf (-47763882702446101488)) (.leaf 0))) (.node (.node (.leaf (-39719064930164110248)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-22064119483593101068)) (.leaf 173848105587777767888)) sdZero1) (.node (.node (.leaf (-68128341587986030128)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-47508562479082513628)) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-45645686998670127080)) (.leaf 0)) (.node (.leaf 145398778045798184) (.leaf 280534412655303513672))) (.node (.node (.leaf 32914549461144883704) (.leaf (-100823283818808384384))) (.node (.leaf 37497873364611197544) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf (-22404923455951266496))) (.node (.leaf (-2587270683756198128)) (.leaf 0))) (.node (.node (.leaf 8399014568607539668) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-7381500298645126964)) (.leaf (-115474503321888389416))) (.node (.leaf (-19450912179317843720)) (.leaf 0))) (.node (.node (.leaf 29355634007640147120) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 36017158093677421700) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 15394113321850060736) (.leaf (-29684821070688759848))) (.node (.leaf 7382903904084991104) (.leaf 0))) (.node (.node (.leaf (-1595594093906742692)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-7130559480649406928)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-23697701926099700624)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 17214471264448814672) (.leaf 0)) sdZero1) (.node (.node (.leaf 78691914481821274744) (.leaf 0)) (.node (.leaf (-84109256026890429336)) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf (-34694895079372360632))) (.node (.leaf (-10713786722054167904)) (.leaf 0))) (.node (.node (.leaf (-50688082270756228876)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-24373108508135703024)) (.leaf 79157870640105821376)) sdZero1) (.node (.node (.leaf (-40075792193812381956)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 1070607531307710660) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-8536266752921156708)) (.leaf 0)) sdZero1) (.node (.node (.leaf 41556419069305133000) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 20233455048813989632) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 36481275868606918136) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 4372923440861881676) (.leaf 0)) (.node (.leaf 19363370913294644696) (.leaf 0))) (.node (.node (.leaf 859467129794028480) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-24723034611914273480)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-22418030434583062768)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-8876979489972927156)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

def specDual7_c22 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 100450252375780546486)) (.node (.leaf 128916012527530794184) (.leaf 0))) (.node (.node (.leaf 426355543939988760252) (.leaf 0)) (.node (.leaf (-168750706152375145328)) (.leaf 586098192699667400158))))
            (.node (.node (.node (.leaf 8645157639043112432) (.leaf 0)) (.node (.leaf 127117646369078675432) (.leaf 0))) (.node (.node (.leaf (-18236292104825147100)) (.leaf (-80510938133423442278))) (.node (.leaf (-24437252863819614560)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-13570146848319679596)) (.leaf 0)) (.node (.leaf 42406859334427047560) (.leaf 95240747576916189998))) (.node sdZero1 (.node (.leaf 24704241761549060912) (.leaf 0))))
            (.node (.node (.node (.leaf 60106823696516679764) (.leaf (-65194296078618547058))) (.node (.leaf 3076079627939925640) (.leaf 0))) (.node (.node (.leaf 122163881314140539800) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-37896271845844510440)) (.leaf (-75052649924627097740))) (.node (.leaf 18675144817331789424) (.leaf 0))) (.node (.node (.leaf (-45672090028596575272)) (.leaf (-365263937874626060504))) (.node (.leaf (-16252586549226281296)) (.leaf 0))))
            (.node (.node (.node (.leaf 90036155948045417704) (.leaf 0)) (.node (.leaf 33682687576421788840) (.leaf 0))) (.node (.node (.leaf (-32215360245055429552)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-178860762943047896048))) (.node (.leaf (-21431760304582409256)) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-84789337987371927528)) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-7398866973130794776)) (.leaf (-384661191021501374048))) sdZero1) (.node (.node (.leaf 39176402806979551104) (.leaf 0)) (.node (.leaf (-26184093246802729144)) (.leaf 0))))
            (.node (.node (.node (.leaf (-39514163719018432624)) (.leaf 546337956127016908236)) (.node (.leaf 21905670478866404224) (.leaf 0))) (.node (.node (.leaf (-26607161733693502160)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-28508457875279476944)) (.leaf 426249625517580882924)) (.node (.leaf 30458838331661720512) (.leaf 0))) (.node (.node (.leaf (-15264238261902708944)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 7619983671111947952) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 76734867462470723552) (.leaf (-141723104157667050632))) (.node (.leaf (-69691087749972452152)) (.leaf 0))) (.node (.node (.leaf (-12846050300403576008)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 13725405273032506488) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 60096839819932966520) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-30396056244416784504)) (.leaf (-384257722881048591640))) (.node (.leaf 35324213278194493984) (.leaf 0))) (.node (.node (.leaf (-44597449552939990788)) (.leaf 33729344444651995272)) (.node (.leaf 4950103602487553528) (.leaf 0))))
            (.node (.node (.node (.leaf 43127843767378097648) (.leaf 22298793152018268816)) (.node (.leaf 36862820838398366176) (.leaf 0))) (.node (.node (.leaf 8923425253326098484) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 84618436366546650244) (.leaf (-51503104167906042168))) sdZero1) sdZero2)
            (.node (.node (.node (.leaf (-31935514664445226332)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-21554403827827563208)) (.leaf 504490670094634268688)) (.node (.leaf 30335808312404490488) (.leaf 0))) (.node (.node (.leaf (-89150984110670498008)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-27978673954267680840)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 34004610241957456176) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 305931536076114144080)) (.node (.leaf (-48109688715503804816)) (.leaf 0))) (.node (.node (.leaf (-48937548422683174424)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-5859644425366758416)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-8644180366898167832)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 25089974089825475424) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

def specDual7_c23 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-6273982834927206560)) (.leaf 0)) sdZero1) (.node (.node (.leaf (-107546740294575667128)) (.leaf (-195562755377077768888))) (.node (.leaf (-28206754911510877648)) (.leaf 0))))
            (.node (.node (.node (.leaf 24009904476264719952) (.leaf 196023354946130807848)) (.node (.leaf (-54596860522756182296)) (.leaf 0))) (.node (.node (.leaf 45389644963448879656) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-65346743072749853208))) (.node (.leaf 14136586725940169400) (.leaf 0))) (.node (.node (.leaf 17623203164478357384) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 11258587473758697528) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 2977402689219736352) (.leaf 2228706455301722352)) (.node (.leaf (-21185376445382995664)) (.leaf 0))) (.node (.node (.leaf (-60841352049551389656)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 9512013600221707496) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 453431952774512864) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-26403681165740069600)) (.leaf 70979840358671187784)) sdZero1) (.node (.node (.leaf (-51069838468349259312)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-5725243065738141968)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-3115005158254119648)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 26082794190061542912) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 71812920885415245840) (.leaf 20974481439910618328)) sdZero1) (.node (.node (.leaf (-30059505560696356680)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-39146397096567576576)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-26479174680455832096)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 52538428696666120992) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      sdZero6))

def specDual7_c24 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-31524500291441651568)) (.leaf 200337907475390873220)) (.node (.leaf (-356867581659999082590)) (.leaf 0))) (.node (.node (.leaf 74704403985515231762) (.leaf (-205750488901541991672))) sdZero1))
            (.node (.node (.node (.leaf 113449706938158059398) (.leaf 0)) (.node (.leaf 1382748602282187738) (.leaf 161980439773405643778))) (.node (.node (.leaf 0) (.leaf (-504479114823084271134))) sdZero1)))
          (.node
            (.node sdZero2 (.node (.node (.leaf 0) (.leaf (-94438555475091200050))) (.node (.leaf 318760880326666344) (.leaf 0))))
            (.node (.node (.node (.leaf 83877174154815497122) (.leaf 0)) (.node (.leaf 31086786473199852758) (.leaf (-116422822182069519038)))) (.node (.node (.leaf 150210015156101921862) (.leaf 0)) (.node (.leaf (-3205057556670889358)) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-27589415378502568968)) (.leaf 0)) (.node (.leaf 0) (.leaf (-172690805499206141728)))) (.node (.node (.leaf (-14669726567087254602)) (.leaf (-334911996249773905684))) (.node (.leaf (-81896402058896508124)) (.leaf 0))))
            (.node (.node (.node (.leaf 170320390698018152098) (.leaf 0)) (.node (.leaf 48699736408210005552) (.leaf 452637806755837215008))) (.node (.node (.leaf (-186346689095004746312)) (.leaf 252397268284046057636)) (.node (.leaf 150008270608055974304) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 55693467680227605200) (.leaf 0)) (.node (.leaf (-122393622539739173350)) (.leaf 5772625879822301796))) (.node (.node (.leaf 121219418422946871364) (.leaf (-23911126957417621040))) (.node (.leaf (-13519619773144717876)) (.leaf 0))))
            (.node (.node (.node (.leaf (-109253464532320322226)) (.leaf 0)) (.node (.leaf (-138462694552109200774)) (.leaf 0))) (.node (.node (.leaf (-33529514329140190962)) (.leaf 0)) sdZero1)))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-659251218299408765596))) (.node (.leaf (-24586344593088752252)) (.leaf 0))) (.node (.node (.leaf 11508186592344385560) (.leaf (-51897598808331453244))) (.node (.leaf (-65933452881089561324)) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf 344311166156677430336)) (.node (.leaf (-114412630439215951616)) (.leaf 0))) (.node (.node (.leaf 213985423795107480096) (.leaf 0)) (.node (.leaf 199380777653715649072) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-102170609549066512700)) (.leaf 322768714610907755484)) (.node (.leaf 46560823522960337208) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 157511489176993579864)) (.node (.leaf (-3655307694746849532)) (.leaf 0))))
            (.node (.node (.node (.leaf (-10659722353634761836)) (.leaf 0)) (.node (.leaf 108953922341078711872) (.leaf 0))) (.node (.node (.leaf 47148564797130155920) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 95868401128765312504) (.leaf (-224840794640637571236)))) (.node (.node (.leaf 185599879382768104286) (.leaf 215294563285623691420)) (.node (.leaf 25803513907597347600) (.leaf 0))))
            (.node (.node (.node (.leaf (-39496558375256865678)) (.leaf (-177280244857300219632))) sdZero1) (.node (.node (.leaf (-95550798068699406976)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-2290282719159172740)) (.leaf (-128849577183116790132))) (.node (.leaf (-56898103555338263724)) (.leaf 0))) (.node (.node (.leaf (-114499672596230574214)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 15720101111442420378) (.leaf 0)) sdZero1) sdZero2)))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 21775161540966338136) (.leaf (-293975067371756070964))) (.node (.leaf 35643237294835676000) (.leaf 0))) (.node sdZero1 (.node (.leaf 0) (.leaf 124908829707012281672))))
            (.node (.node (.node (.leaf 40103606241054946512) (.leaf 0)) (.node (.leaf 29689182770302443736) (.leaf 293803852436821781752))) (.node (.node (.leaf (-98764085151154231120)) (.leaf 0)) (.node (.leaf 13979515608903488816) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-3793386330247169488)) (.leaf 0)) (.node (.leaf 2147996668273825160) (.leaf (-304755847254068634064)))) (.node (.node (.leaf 16147430260391467536) (.leaf 0)) (.node (.leaf 31021265480608300408) (.leaf 0))))
            (.node (.node (.node (.leaf (-41737766945339877976)) (.leaf 170793189657067345536)) (.node (.leaf 42241806461606557112) (.leaf 0))) (.node (.node (.leaf (-42934030706192185592)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 89163168719200880) (.leaf 0)) (.node (.leaf 30240578150335715592) (.leaf 682217938478540441888))) (.node (.node (.leaf (-32452338481018487856)) (.leaf 8729968487740210680)) (.node (.leaf 11934467722932522960) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf 126334535642374794712)) (.node (.leaf (-57131453530736955064)) (.leaf 0))) (.node (.node (.leaf (-17936237741331132888)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 30050639829233669896) (.leaf (-192394638248301669856))) (.node (.leaf 1102557487635589648) (.leaf 0))) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-4128732209989064680)) (.leaf (-18587572385608742544))) (.node (.leaf (-86360387230788780424)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-64735655203229128256))) (.node (.leaf 21811054173732663416) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf (-68194212548733897064))) (.node (.leaf (-2454610210012205064)) (.leaf 0))) (.node (.node (.leaf (-29148179594534115600)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 52778175803874798832) (.leaf (-8171872652491353048))) (.node (.leaf (-71188057458708556760)) (.leaf 0))) (.node (.node (.leaf 32499100584383523400) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 13376684982894239896) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 75315489419065065192) (.leaf 564981915755062564304)) (.node (.leaf 15775718017016997344) (.leaf 0))) (.node (.node (.leaf (-39953491784356124184)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-44434991015521758048)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-46012039175507071544)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))))

def specDual7_c25 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 40273208980284306536) (.leaf 42855079681281588220)) (.node (.leaf (-10857355075901579768)) (.leaf 0))) (.node (.node (.leaf (-1035772252146907424)) (.leaf 0)) (.node (.leaf (-21462168216121222328)) (.leaf 0))))
            (.node (.node (.node (.leaf 6228023496337742640) (.leaf 0)) (.node (.leaf 8686529790281987680) (.leaf (-188846170360585435272)))) (.node (.node (.leaf 34075820762120206536) (.leaf 120820727237978372656)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-47490416834884037776)) (.leaf 0)) (.node (.leaf (-13995749356654535688)) (.leaf 48296793427527647832))) (.node (.node (.leaf 0) (.leaf (-60081582873631935624))) (.node (.leaf 8823062284994013480) (.leaf 0))))
            (.node (.node (.node (.leaf 38744277452228212368) (.leaf (-126428851199628668808))) (.node (.leaf 19172182947958604112) (.leaf 0))) (.node (.node (.leaf 43470431641610736800) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-28286948818680123896)) (.leaf 0)) (.node (.leaf 17819462808314265552) (.leaf (-182574956594435910320)))) (.node (.node (.leaf (-16027126344410103000)) (.leaf 22687883440086374784)) sdZero1))
            (.node (.node (.node (.leaf 20378461093467814896) (.leaf (-136439908861648606976))) (.node (.leaf (-6352092879755562608)) (.leaf 0))) (.node (.node (.leaf 13265797324205776912) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 8916209379221989296) (.leaf (-9843037795265912016))) (.node (.leaf (-29165580164471996784)) (.leaf 0))) (.node (.node (.leaf (-9777301691748843728)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 12814431767178966032) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 5107978958662362760) (.leaf 0)) (.node (.leaf (-3877024364836516880)) (.leaf (-126903266157788053112)))) (.node (.node (.leaf (-42047773739143487480)) (.leaf (-59054469832858834912))) (.node (.leaf (-20271193223393599584)) (.leaf 0))))
            (.node (.node (.node (.leaf 7711223362845258880) (.leaf (-100625861821228223264))) (.node (.leaf (-11416168951436713952)) (.leaf 0))) (.node (.node (.leaf 22080970535689937584) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-25002406975213139328)) (.leaf 0)) (.node (.leaf (-2461898528662789664)) (.leaf 0))) (.node (.node (.leaf (-2587421794002293840)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 36785427517212552848) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 25304065619373752416) (.leaf 0)) (.node (.leaf (-15264174584532781472)) (.leaf 0))) (.node (.node (.leaf (-17643204889322776504)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-3290284448319355544)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-755315796146965920)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 73485914771247375768) (.leaf 116909331699927786524)) (.node (.leaf 54104068085999059584) (.leaf 0))) (.node (.node (.leaf (-51898151657768500648)) (.leaf 138966691990104539536)) (.node (.leaf 7632087292266390736) (.leaf 0))))
            (.node (.node sdZero1 (.node (.leaf 45626974569432868352) (.leaf 0))) (.node (.node (.leaf 44577206902147609640) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 14034548605744409280) (.leaf (-23424272188055749056))) sdZero1) sdZero2)
            (.node (.node (.node (.leaf 5613819442297763712) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 23376209825136614584) (.leaf 7332568614944846416)) (.node (.leaf 10270150108130612848) (.leaf 0))) (.node (.node (.leaf (-31175977566494580224)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 7116330009552163864) (.leaf 0)) sdZero1) sdZero2))
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-17131473723252099536)) (.leaf 0)) (.node (.leaf 24899830904149200128) (.leaf 0))) (.node (.node (.leaf (-13544165947638010016)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-29749571956578831440)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-4227045390311198720)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 2692687854668279040) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

def specDual7_c26 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 75203509808066594528) (.leaf 0)) (.node (.leaf 4236825079866634704) (.leaf (-118960477359978672556)))) (.node (.node (.leaf 0) (.leaf 124114786410815529496)) (.node (.leaf 3968069584613289960) (.leaf 0))))
            (.node (.node (.node (.leaf 19539300123828994440) (.leaf (-5436725561498812768))) (.node (.leaf 10310572775123581120) (.leaf 0))) (.node (.node (.leaf (-18066121326864421064)) (.leaf 32271570863952837016)) (.node (.leaf 26456489087931941928) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-76825319248306747696)) (.leaf 0)) (.node (.leaf 27066714523924091896) (.leaf 240130238279415585016))) (.node (.node (.leaf (-37153515071881853224)) (.leaf (-49832285717471923024))) (.node (.leaf 11275979431511148688) (.leaf 0))))
            (.node (.node (.node (.leaf (-11096359383098447768)) (.leaf 4042086343573283600)) (.node (.leaf 25078066850644060416) (.leaf 0))) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 38793498960928969568) (.leaf (-28156195899732357776))) (.node (.leaf (-38857413599295546072)) (.leaf 0))) (.node (.node (.leaf 61112566669730464312) (.leaf 0)) (.node (.leaf 19568337731262602352) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf (-124294810372166867648))) (.node (.leaf 28530365788589694216) (.leaf 0))) (.node (.node (.leaf (-20876436558828926872)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-24889855519962808760)) (.leaf 195080355937824365104)) (.node (.leaf (-3486104902051238712)) (.leaf 0))) (.node (.node (.leaf (-32850077786331663240)) (.leaf 0)) sdZero1))
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-40812634047804276592)) (.leaf 0)) (.node (.leaf 26789248931451897832) (.leaf 167566010029703673880))) (.node (.node (.leaf (-20167965201561012272)) (.leaf (-21002752266598286976))) sdZero1))
            (.node (.node (.node (.leaf 10658444956060256720) (.leaf 0)) (.node (.leaf 3612938635351412128) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 32104013431101363104)) (.node (.leaf 3612938635351412128) (.leaf 0))) (.node (.node (.leaf (-28410316731070385088)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-29220902849646044240)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 69506447979341818336)) (.node (.leaf 38694285508070797208) (.leaf 0))) (.node (.node (.leaf (-29532608218444649920)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-29339670035871041632)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-22519165154288829120)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf (-45268343750743630576)) (.leaf 240375331706268277596))) (.node (.node (.leaf 0) (.leaf (-157793828818107903552))) (.node (.leaf 28216763719418788272) (.leaf 0))))
            (.node (.node (.node (.leaf 56799851940361600280) (.leaf 49609131187632131616)) (.node (.leaf 21344313793760621952) (.leaf 0))) (.node (.node (.leaf 11349836545918286240) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-7639454538561179624)) (.leaf 38450712498242620544)) sdZero1) (.node (.node (.leaf (-6795956994347304104)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-15273481529960714456)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 29621442874081576072) (.leaf 0)) (.node (.leaf (-10219716488023526704)) (.leaf 0))) (.node (.node (.leaf 24930158901993413432) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-1580838111834515552)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 907167399131864936) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 20784979266956182096) (.leaf 0)) (.node (.leaf 39897653590963959008) (.leaf 0))) (.node (.node (.leaf 33683309931999738600) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 34892430398092097616) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-10065500426585851152)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 31060437362844349432) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

def specDual7_c27 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-13876873145631956488)) (.leaf 0)) (.node (.leaf (-15125047785932809208)) (.leaf 43588384591303731364))) (.node (.node (.leaf 29948706610828720352) (.leaf (-146848386002991553480))) (.node (.leaf (-27090115396107690280)) (.leaf 0))))
            (.node (.node (.node (.leaf 64269131955336717576) (.leaf (-212692134404479461064))) (.node (.leaf (-14634151092237010912)) (.leaf 0))) (.node (.node (.leaf 54924748501237233232) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-33169112579736315776)) (.leaf 147349153332320988776)) (.node (.leaf (-14634151092237010912)) (.leaf 0))) (.node (.node (.leaf (-24140374466599685048)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-47070145299789805984)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-5175405536715169520)) (.leaf 60581361869701911728)) (.node (.leaf 3215471858582344976) (.leaf 0))) (.node (.node (.leaf (-7730482798162226760)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-45605477129290373040)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-246753053132065392)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-7966780819395522872)) (.leaf 7959259936141339304)) (.node (.leaf (-19458815972453006128)) (.leaf 0))) (.node (.node (.leaf (-3527734821926200472)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-4351815651718663560)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-26890426290797005176)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        sdZero5))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-46007525740756491448)) (.leaf 39878583337100167676)) (.node (.leaf (-87884619999847870592)) (.leaf 0))) (.node (.node (.leaf (-24047006893349359896)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 8293759447411929712) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-10355809881766074400)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-14267345729309382488)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-12103846547076848416)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)))

def specDual7_c28 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-31524500291441651568)) (.leaf 0)) (.node (.leaf 228694972467598393752) (.leaf 0))) (.node (.node (.leaf (-136785051776067660276)) (.leaf 126228444137219275846)) (.node (.leaf (-185750356095936356248)) (.leaf 0))))
            (.node (.node (.node (.leaf 132480139708876409624) (.leaf 0)) (.node (.leaf (-89419420311927995436)) (.leaf (-627512197670992637422)))) (.node (.node (.leaf 98077403213828114004) (.leaf 0)) (.node (.leaf (-4292010134536164932)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 139363920052835488912) (.leaf 0)) (.node (.leaf (-24224657392183047872)) (.leaf 231128780653776856468))) (.node sdZero1 (.node (.leaf 85999477491039182572) (.leaf 0))))
            (.node (.node (.node (.leaf (-101669723765788859664)) (.leaf 121269855056518411000)) (.node (.leaf 84278518916782760748) (.leaf 0))) (.node (.node (.leaf (-14440232243490094192)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-39785512941069616016)) (.leaf 0)) (.node (.leaf 0) (.leaf (-11000484951066782836)))) (.node (.node (.leaf 10126580668028040316) (.leaf 100089490455312201340)) (.node (.leaf 37387694440981453512) (.leaf 0))))
            (.node (.node (.node (.leaf (-42491825962747135660)) (.leaf 145950771265095922864)) (.node (.leaf 31249950769839257744) (.leaf 0))) (.node (.node (.leaf (-80350082645262991424)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-279720430697167720592))) sdZero1) (.node (.node (.leaf 84887738533741828524) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 65558567397433377588) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 57434513011852182896) (.leaf (-791475941910788466608))) (.node (.leaf (-102664929966264837536)) (.leaf 0))) (.node sdZero1 (.node (.leaf 13117811912171448984) (.leaf 0))))
            (.node (.node (.node (.leaf 75124608480240925744) (.leaf 0)) (.node (.leaf 9885816630837002856) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-52551639478011963920)) (.leaf (-156447179013618304448))) (.node (.leaf 9885816630837002856) (.leaf 0))) (.node (.node (.leaf 43280521996834075952) (.leaf 0)) sdZero1))
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 863145006133764568808)) (.node (.leaf 2351475771820838248) (.leaf 0))) (.node (.node (.leaf (-1462824212903494920)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-21656971929106809080)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 76071134305490679552) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 27634612205059445440) (.leaf 0)) (.node (.leaf 17357366794208437936) (.leaf 0))) (.node (.node (.leaf 37602277698361564016) (.leaf 232523834099849247648)) (.node (.leaf 5450937038449261696) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf 76620775198893651272)) (.node (.leaf (-30217538858937690336)) (.leaf 0))) (.node (.node (.leaf 47965305907460484720) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-72821120135888571720))) (.node (.leaf (-21121014054437096896)) (.leaf 0))) (.node (.node (.leaf 40202987855424044920) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 21551084755701752880) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-33326100808449805736)) (.leaf 102959424415479477440)) (.node (.leaf 5607016421161897712) (.leaf 0))) (.node (.node (.leaf 12071641724793094912) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-33206826976664879432)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-32279584776105543120)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 57482425703248343600) (.leaf 0)) (.node (.leaf 33153572637140705936) (.leaf 0))) (.node (.node (.leaf 50240958320413083616) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-31704048192118076360)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-2247252040925412456)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        sdZero5)))

def specDual7_c29 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 10638874862105690688) (.leaf 114493695333186131120)) (.node (.leaf (-15024787370942335568)) (.leaf 0))) (.node (.node (.leaf (-86341547589850037824)) (.leaf (-88513108133216382184))) sdZero1))
            (.node (.node (.node (.leaf 0) (.leaf 77969974447692750456)) (.node (.leaf 2851933468907808768) (.leaf 0))) (.node (.node (.leaf (-27618035012659216944)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-153061489990014269088))) (.node (.leaf 2851933468907808768) (.leaf 0))) (.node (.node (.leaf (-22030542525934318536)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 69280265293943069296) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 7660319190959110960) (.leaf (-107245839961790853072))) (.node (.leaf 6855760421144310576) (.leaf 0))) (.node (.node (.leaf 35300818518518326232) (.leaf 0)) sdZero1))
            sdZero3)
          (.node
            (.node (.node (.node (.leaf (-8526576747480374704)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf (-7406367122722813984)) (.leaf 0))) (.node (.node (.leaf (-19961633606151315272)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 6349968206488583760) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 32174248985685147048) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-18984688017133507312)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-7422001698104356920)) (.leaf (-47486672719412712752))) (.node (.leaf 99352168965466202528) (.leaf 0))) (.node (.node (.leaf (-39884340965099822632)) (.leaf 0)) sdZero1))
            sdZero3)
          (.node
            (.node (.node (.node (.leaf 29660160072340993600) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-14083697912659689864)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 12809942787351539904) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)))

def specDual7_c30 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-72550921794824576976)) (.leaf 269143855259361718256)) sdZero1) (.node (.node (.leaf (-285234659111196719624)) (.leaf (-186529149865782135136))) (.node (.leaf (-21757947808487848576)) (.leaf 0))))
            (.node (.node (.node (.leaf 89503455765825176904) (.leaf 189255772300528584208)) (.node (.leaf (-64574784362623307616)) (.leaf 0))) (.node (.node (.leaf 1876125937942616576) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 56370541671606449816) (.leaf (-317024065040317886560))) (.node (.leaf (-13255494794406246240)) (.leaf 0))) (.node (.node (.leaf 123941025669670692144) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 28566479770582161584) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 135315504592007581328)) (.node (.leaf 9927142316120703824) (.leaf 0))) (.node (.node (.leaf (-2102110357314530856)) (.leaf 0)) sdZero1))
            sdZero3)
          (.node
            (.node (.node (.node (.leaf (-46446208180201604992)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 70392360527705411760) (.leaf 40838587246639338672)) (.node (.leaf 22140144162337525680) (.leaf 0))) (.node (.node (.leaf 32514715360679228960) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-26322352082523467416)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 9484141016465093384) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 14840551154016894464) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 96885588032862952208) (.leaf 95517166476960123232)) (.node (.leaf 64858359069443551584) (.leaf 0))) (.node (.node (.leaf 10315635609428696000) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-18561124086268751296)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 56354132204518144) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-14545743222130879368)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 28871898710663022400) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)))

def specDual7_c31 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf (-56281710123763482656)) (.leaf 0))) (.node (.node (.leaf (-808006056003064672)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 17201156945340600096) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-53785479561167416704)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 12754168413916912400) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 27761187813217137344) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 19400764648206837112) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)
      sdZero6))

def specDual7_c32 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 176997515700917403816) (.leaf 0))) (.node (.node (.leaf (-238472978184606365970)) (.leaf 0)) (.node (.leaf (-384064837534966381086)) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf 7456872182264404164)) sdZero1) (.node (.node (.leaf 0) (.leaf 518487340914769091189)) (.node (.leaf (-289327973085660169994)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 126253940519908286584) (.leaf 0)) (.node (.leaf 0) (.leaf 446723032475290509992))) (.node sdZero1 (.node (.leaf 398615155500682221622) (.leaf (-128455677720540251166)))))
            (.node (.node (.node (.leaf 0) (.leaf (-115642813467310820516))) sdZero1) (.node (.node (.leaf 200913605252962488448) (.leaf 0)) (.node (.leaf (-14954657411928655112)) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-180409124432599815632)) (.leaf 0)) sdZero1) (.node sdZero1 (.node (.leaf 0) (.leaf 109693083329428265072))))
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf (-393300781715978637607)))) (.node (.node (.leaf (-57912906935570716944)) (.leaf 0)) (.node (.leaf 0) (.leaf (-169371046220665578939))))))
          (.node
            (.node sdZero2 (.node (.node (.leaf (-202712060187344612248)) (.leaf 0)) (.node (.leaf 0) (.leaf (-319968097667077361986)))))
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf (-48359455617450056115)))) (.node (.node (.leaf (-72756639920947055618)) (.leaf 446765291991367015961)) (.node (.leaf (-115369556874485152246)) (.leaf 0)))))))
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 564551463738369338818) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-48523324495877678760)) (.leaf 0)) (.node (.leaf 0) (.leaf (-162012823977823947914)))) (.node sdZero1 (.node (.leaf (-55113836833309107890)) (.leaf (-219727537079045369518))))))
          (.node
            (.node (.node (.node (.leaf (-36717689070503421520)) (.leaf (-193370849036464653034))) sdZero1) sdZero2)
            (.node (.node (.node (.leaf 0) (.leaf 113627161613559331426)) (.node (.leaf (-225301830329320692736)) (.leaf 0))) (.node sdZero1 (.node (.leaf 263618723428657621876) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 188653900933197740580)) sdZero1) (.node (.node (.leaf (-198002025758334290840)) (.leaf 135223116841355877962)) (.node (.leaf (-351437182625919206254)) (.leaf 0))))
            (.node (.node sdZero1 (.node (.leaf (-154031397728645892452)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-511966499354425939542))) (.node (.leaf (-163687824784741757250)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-29851502025620673632)) (.leaf 0)) (.node (.leaf (-223016480688160857756)) (.leaf 168521914421368109468))) (.node sdZero1 (.node (.leaf 54436177084925727600) (.leaf 0))))
            (.node sdZero2 (.node (.node (.leaf 21243199552156929944) (.leaf 0)) sdZero1))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 34393878734324556296) (.leaf 0)) (.node (.leaf 138864489304697014470) (.leaf 0))) (.node sdZero1 (.node (.leaf 0) (.leaf 498283924263212149266))))
            (.node (.node sdZero1 (.node (.leaf (-192331811914856273580)) (.leaf (-302028641400263326434)))) (.node (.node (.leaf 170913620116339680878) (.leaf (-497035670360894338516))) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-20780957137014788712)) (.leaf (-538811198161153561064))) sdZero1) (.node (.node (.leaf 57864459796317228636) (.leaf 0)) (.node (.leaf (-144576996831491065626)) (.leaf 8238504209626212872))))
            (.node (.node (.node (.leaf 14256236422709139146) (.leaf 377144643172265017518)) (.node (.leaf (-275027788979898342522)) (.leaf 0))) (.node (.node (.leaf (-158466300595446697258)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-95591573214058806542)) (.leaf 0)) (.node (.leaf (-64472050390228875056)) (.leaf 0))) (.node sdZero1 (.node (.leaf 0) (.leaf 128683927248503387420))))
            (.node (.node (.node (.leaf (-268964054973762756410)) (.leaf 0)) (.node (.leaf (-461882490341603822416)) (.leaf 0))) (.node (.node (.leaf 70856174202664336404) (.leaf 183994873447715111694)) (.node (.leaf 150070081302771403022) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-30137146087513257774)) (.leaf 0)) (.node (.leaf (-417072250262500549746)) (.leaf (-5834792022623869168)))) (.node (.node (.leaf 53097198832550628264) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 0) (.leaf (-190479037106057362558))) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 111282178539802764478) (.leaf 0)) (.node (.leaf (-170820207174088863650)) (.leaf 86979550193891348268))) (.node (.node (.leaf (-66994481873024368402)) (.leaf 0)) (.node (.leaf 0) (.leaf (-103952992898731015104)))))
            (.node (.node (.node (.leaf (-172518134202863525320)) (.leaf 0)) sdZero1) (.node (.node (.leaf 0) (.leaf 585118047260615701216)) (.node (.leaf 32960927713431435916) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-153383231405100127418)) (.leaf 218721410071121619032)) (.node (.leaf 416928844518304949032) (.leaf 0))) (.node (.node (.leaf 55407385168668954402) (.leaf 0)) (.node (.leaf 173533489211030636904) (.leaf 0))))
            (.node (.node (.node (.leaf (-176768586159106819818)) (.leaf 0)) (.node (.leaf (-5441914040931686506)) (.leaf 0))) sdZero2)))
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf 254060900654493591432))) (.node (.node (.leaf 0) (.leaf (-314649235965624834688))) (.node (.leaf 196368123333384778612) (.leaf 0))))
            (.node (.node sdZero1 (.node (.leaf (-251574524548341589808)) (.leaf 0))) (.node (.node (.leaf (-36593313569214009670)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node sdZero1 (.node (.leaf 15226415319304557968) (.leaf 0))) (.node (.node (.leaf (-155619270487677614210)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 50308141462623644926) (.leaf 0)) sdZero1) sdZero2))))))

def specDual7_c33 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-105138296876324115712)) (.leaf 859183792132625544888)) (.node (.leaf 43619102217589336483) (.leaf 0))) (.node (.node (.leaf (-614882612316659423996)) (.leaf 0)) (.node (.leaf (-270210253899979724878)) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf (-676399429372486822742))) sdZero1) (.node (.node (.leaf 149457586055555841318) (.leaf 0)) (.node (.leaf 0) (.leaf (-15649670116983352317))))))
          (.node
            (.node (.node (.node (.leaf (-99252718642292527754)) (.leaf 0)) sdZero1) (.node (.node (.leaf 0) (.leaf (-350473818950706163951))) (.node (.leaf 324716271399701849804) (.leaf 0))))
            (.node (.node (.node (.leaf (-247333412694344227484)) (.leaf 0)) (.node (.leaf 0) (.leaf (-427258033839307282227)))) (.node (.node (.leaf 0) (.leaf 604088448395849197397)) (.node (.leaf (-366302687221088980587)) (.leaf 0))))))
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 429391977565422401962) (.leaf 15211557937999068661))) (.node (.node (.leaf 140554502265309508306) (.leaf 240806185623866347535)) sdZero1))
            (.node (.node (.node (.leaf (-38404988607831580612)) (.leaf 0)) (.node (.leaf 0) (.leaf 18742147542410826817))) (.node sdZero1 (.node (.leaf 82359382495611898447) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 48158953994029071296) (.leaf 0)) (.node (.leaf (-285214642228825561170)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 157397904045602506829)) (.node (.leaf (-77199843693909889127)) (.leaf 0))))
            (.node (.node (.node (.leaf 53831408629863111130) (.leaf 0)) sdZero1) (.node (.node (.leaf (-44552024334825470280)) (.leaf 0)) sdZero1)))))
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf 8142684221480788322))) (.node (.node (.leaf 0) (.leaf (-774807966165074868688))) (.node (.leaf 504014937237372986044) (.leaf 0))))
            (.node sdZero2 (.node (.node (.leaf (-2100399051941587470)) (.leaf 376038902114717853874)) (.node (.leaf (-234444475484735726780)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 137750959862873047274) (.leaf (-257832821970996510132))) (.node (.leaf 53787679398375565428) (.leaf 0))) (.node (.node (.leaf 79608774627970952326) (.leaf 52481050792262343294)) sdZero1))
            (.node (.node (.node (.leaf 0) (.leaf 350439765018983728584)) sdZero1) (.node (.node (.leaf (-175810842242743861618)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 62397281365173489924) (.leaf 0)) (.node (.leaf 210760299051127801670) (.leaf 0))) (.node (.node (.leaf 211284327233410717663) (.leaf 84768225434249660062)) (.node (.leaf 46737393487418415470) (.leaf 0))))
            (.node (.node (.node (.leaf 144001446361785932689) (.leaf 20428381089003584138)) sdZero1) (.node (.node (.leaf (-9284970025835079906)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-120639148521177323646))) sdZero1) (.node (.node (.leaf (-94242147557916330083)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-113186381011972186907)) (.leaf 0)) sdZero1) sdZero2)))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 76301745895743811186) (.leaf 0)) (.node (.leaf 492373082608923560472) (.leaf 0))) (.node (.node (.leaf (-48794698357942277984)) (.leaf 41409806951185628288)) sdZero1))
            (.node sdZero2 (.node (.node (.leaf 8458502101817873210) (.leaf 1059659961029465234)) (.node (.leaf 15080365147340368798) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 107228454737093792138) (.leaf 7764002441732286268)) sdZero1) (.node (.node (.leaf (-66320302084757259260)) (.leaf (-203435427697649656060))) sdZero1))
            (.node (.node (.node (.leaf 218982772950292940252) (.leaf (-78768923008359929796))) sdZero1) (.node (.node (.leaf 102939837450616226094) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-60829869485268937358)) (.leaf 189588993287809655334)) sdZero1) (.node (.node (.leaf (-114551298300437691862)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 0) (.leaf (-30014645145392219370))) (.node (.leaf 202087638582564311420) (.leaf 0))) sdZero2))
          (.node
            (.node sdZero2 (.node (.node (.leaf 68900329735887227730) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 5881868867152055610) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 67862595185189378158) (.leaf 27204549800404686316)) sdZero1) (.node (.node (.leaf (-179133936488346948226)) (.leaf (-175906630015796710412))) (.node (.leaf (-68780931233414672332)) (.leaf 0))))
            (.node (.node (.node (.leaf 87003936616514828358) (.leaf (-212508543960592798504))) sdZero1) (.node (.node (.leaf 188337629518336502206) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node sdZero1 (.node (.leaf (-108605453605110490340)) (.leaf 0))) (.node (.node (.leaf (-48423020478065581952)) (.leaf 0)) sdZero1))
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-8077691933620131772)) (.leaf 0)) (.node (.leaf 27254221684157803404) (.leaf 0))) (.node (.node (.leaf (-12036921260063208192)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-111804163276038278120)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-11122586946084280368)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))))

def specDual7_c34 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 25507757651738212784) (.leaf 11967385472023866516)) (.node (.leaf (-102191117906296414098)) (.leaf 0))) (.node (.node (.leaf (-409982867325450115652)) (.leaf (-450963638261799373820))) sdZero1))
            (.node (.node (.node (.leaf (-109784196623192649774)) (.leaf 0)) (.node (.leaf 81680108118019218610) (.leaf 0))) (.node (.node (.leaf (-253708300887243966224)) (.leaf (-66723151046589502498))) sdZero1)))
          (.node
            (.node sdZero2 (.node (.node (.leaf 112347675040971755680) (.leaf (-174468516728130574222))) sdZero1))
            (.node (.node (.node (.leaf 68216976238745831584) (.leaf 301384916604662005862)) (.node (.leaf (-410880893554179940356)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-53486753032388903496))) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-22539933507529015114)) (.leaf 0)) (.node (.leaf 0) (.leaf (-428837924070266192760)))) (.node (.node (.leaf 0) (.leaf 331551265912134571354)) sdZero1))
            (.node (.node (.node (.leaf 0) (.leaf (-160922122322710536638))) (.node (.leaf 62012048617989940936) (.leaf 0))) (.node (.node (.leaf 118211884245163693198) (.leaf 548411067508228178924)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-56548202406560469272)) (.leaf 0)) (.node (.leaf 142325388633528299614) (.leaf 620492036341995828334))) sdZero2)
            (.node (.node (.node (.leaf 32822803372447280310) (.leaf (-317094423404747800346))) (.node (.leaf 11510811364864714280) (.leaf 0))) (.node (.node (.leaf 156858991727720303092) (.leaf 0)) sdZero1)))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 155803122544229030648) (.leaf 260143690589875252342)) (.node (.leaf 54338131790201309536) (.leaf 0))) (.node (.node (.leaf (-503580219818218958506)) (.leaf (-626574117855080489928))) sdZero1))
            (.node (.node (.node (.leaf 290651247360467013092) (.leaf (-419683701779382384518))) sdZero1) (.node (.node (.leaf 443310256305052250774) (.leaf 396094495424763183596)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 13493149572134145832) (.leaf 270289157707960410370)) sdZero1) (.node (.node (.leaf 196665482498017392364) (.leaf 0)) (.node (.leaf 442563684770010566342) (.leaf 0))))
            (.node (.node (.node (.leaf (-74468480633928193684)) (.leaf (-143765952559068009318))) sdZero1) (.node (.node (.leaf 153953703151876581350) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf (-207444526768293120732)))) (.node (.node (.leaf (-361702894881351071676)) (.leaf 0)) (.node (.leaf (-554884609160065435096)) (.leaf 0))))
            (.node (.node (.node (.leaf 673986738827377846674) (.leaf 0)) (.node (.leaf 673620530085348961126) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf 150518270118340329376) (.leaf (-565897422016573799128))) sdZero1) (.node (.node (.leaf 386514967463418358364) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-168835027194818308212)) (.leaf 0)) sdZero1) sdZero2)))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-34426881251361494134)) (.leaf (-574658856447512794776))) sdZero1) (.node sdZero1 (.node (.leaf (-486719764750605633986)) (.leaf 449195036990318055736))))
            (.node (.node (.node (.leaf 384039328730003962498) (.leaf 0)) (.node (.leaf (-81030290949074694952)) (.leaf 0))) (.node (.node (.leaf 181005463736148831582) (.leaf 0)) (.node (.leaf 122403256928973262414) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-141430286854710695252)) (.leaf 0)) (.node (.leaf 6897400256831833666) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-7516988002546030044))) (.node (.leaf 20325651602747545016) (.leaf 0))))
            (.node (.node (.node (.leaf (-78662534492303840464)) (.leaf (-217278006260898266978))) (.node (.leaf 89135250696226904802) (.leaf 0))) (.node (.node (.leaf (-49247375333704726958)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 86072423260235979148) (.leaf 0)) (.node (.leaf 186305016765321999804) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-372641824873514017372))) (.node (.leaf 183309328115146855038) (.leaf 0))))
            (.node (.node (.node (.leaf (-170786237683671320224)) (.leaf 74711180475045620018)) (.node (.leaf (-202384196730405462708)) (.leaf 0))) (.node (.node (.leaf (-50269289449081572130)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 55192608423671281454) (.leaf (-99912342150549607278))) (.node (.leaf 380358171204658689576) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf 54028703660441146276) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-45369052794560890394)) (.leaf 0)) (.node (.leaf 0) (.leaf 135310021567299478984))) (.node (.node (.leaf 71200415407894279742) (.leaf (-229180214658855774992))) (.node (.leaf 288690206531485210098) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf 240600902932872472736)) sdZero1) (.node (.node (.leaf (-77289576968658869200)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-95005728479189730768)) (.leaf 187123434612661652916)) (.node (.leaf (-105259388237421067140)) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf 34629905684223586432) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-100157136367520208256)) (.leaf (-100861661968071712704))) (.node (.leaf 190782655075003944306) (.leaf 0))) (.node (.node (.leaf 140874371332511148272) (.leaf 0)) sdZero1))
            sdZero3)
          (.node
            (.node (.node (.node (.leaf (-136373170809865922144)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))))

def specDual7_c35 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 96970404443935855784) (.leaf 0)) (.node (.leaf 0) (.leaf 26041376864357383124))) (.node (.node (.leaf 0) (.leaf (-326118691065499630932))) (.node (.leaf 374956796607675776918) (.leaf 0))))
            (.node (.node (.node (.leaf 15973365540156680290) (.leaf 0)) (.node (.leaf 0) (.leaf 246702735924567972536))) (.node (.node (.leaf 6525131533146677110) (.leaf (-479805115480288424554))) (.node (.leaf 289475856644372261726) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 39229026004742649248) (.leaf 350724229019154206790)) sdZero1) (.node (.node (.leaf 0) (.leaf (-8307121205983849184))) (.node (.leaf 159234929887355351338) (.leaf 0))))
            (.node (.node (.node (.leaf (-59698637087528421264)) (.leaf (-25608728270676670938))) sdZero1) (.node (.node (.leaf 68827094655700274506) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-855641239807112800)) (.leaf 26556825995421872428)) (.node (.leaf (-344054802611144548334)) (.leaf 0))) (.node (.node (.leaf (-69479429519667712672)) (.leaf 0)) (.node (.leaf (-200792093133546948592)) (.leaf 0))))
            (.node (.node (.node (.leaf 130143819596534292090) (.leaf 169136943481865106860)) (.node (.leaf 136369308164121932230) (.leaf 0))) (.node (.node (.leaf (-72852784422515180956)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 49924994221140086004)) (.node (.leaf 192237894042767251516) (.leaf 0))) (.node (.node (.leaf (-22094502764693072436)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-166312996435626871652)) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-118756903725579286450)) (.leaf 0)) sdZero1) (.node (.node (.leaf 230771148862896486818) (.leaf 279367375175621490588)) sdZero1))
            (.node (.node (.node (.leaf (-348413788735561340176)) (.leaf (-156875683589097951136))) (.node (.leaf (-305424353549673463954)) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-140554842707772887798)) (.leaf 47013054757916830024)) (.node (.leaf (-417679334910128504462)) (.leaf 0))) (.node (.node (.leaf (-186916346428692499454)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 115870983215374400934) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-34500424881834577650)) (.leaf (-50103325720819920836))) (.node (.leaf (-583882250486103516476)) (.leaf 0))) (.node (.node (.leaf 22626585449960833744) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-215453405222526214548)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-109417527017730137004)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 100385815413351197658) (.leaf 0)) (.node (.leaf 0) (.leaf 99254163346022989830))) (.node (.node (.leaf 161087330000492634764) (.leaf 0)) (.node (.leaf 14776031066031628108) (.leaf 0))))
            (.node (.node (.node (.leaf (-157801999690083414110)) (.leaf 0)) (.node (.leaf (-436615104952677081370)) (.leaf 0))) (.node (.node (.leaf 43347216375528877792) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-10861615989424005196)) (.leaf 106963096219901983784)) sdZero1) (.node (.node (.leaf (-149638584495083150264)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 186177504996043013688) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 8536204458625776144) (.leaf 38533228107375882144)) (.node (.leaf (-44473284461409772516)) (.leaf 0))) (.node (.node (.leaf (-61942102328869107552)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 148252225551071732312) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 84125678105187770548) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 22204718193186164816) (.leaf 225214116543998711232)) (.node (.leaf 35868422461621220840) (.leaf 0))) (.node (.node (.leaf 78569879911732172736) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 129770442778331506000) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 20194697363731604160) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 9959629941409819040) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

def specDual7_c36 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-34306325559936647024)) (.leaf 0)) (.node (.leaf 251291953652330745633) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-397963496658082148598))) sdZero1))
            (.node (.node (.node (.leaf 183380884834883391350) (.leaf 0)) sdZero1) (.node (.node (.leaf 247697776113005481222) (.leaf 0)) (.node (.leaf 409972330713692340278) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-139521717173969199172)) (.leaf 0)) (.node (.leaf 0) (.leaf (-7559468094784411241)))) (.node sdZero1 (.node (.leaf (-242166706819618051606)) (.leaf 0))))
            (.node (.node (.node (.leaf (-37305591066255844518)) (.leaf 0)) (.node (.leaf 0) (.leaf (-45649024035538256048)))) (.node (.node (.leaf 18898435342514055728) (.leaf 0)) (.node (.leaf (-178578791568558959531)) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 276804202924538756556) (.leaf 385153976309413037728)) sdZero1) (.node sdZero1 (.node (.leaf 444349081977955374480) (.leaf (-327223715625788431927)))))
            (.node (.node (.node (.leaf 0) (.leaf (-160836884096683858559))) sdZero1) (.node (.node (.leaf 249228352041334229374) (.leaf 106879888664747406319)) (.node (.leaf 142779172972425632121) (.leaf 0)))))
          (.node
            (.node (.node sdZero1 (.node (.leaf 63136015327683853279) (.leaf 64613166727868226951))) (.node (.node (.leaf 0) (.leaf 203715270115659086615)) sdZero1))
            (.node (.node (.node (.leaf 3066063581215870076) (.leaf (-65351106103775403057))) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-139403285471223798004)) (.leaf 0)) (.node (.leaf (-114224994129486137118)) (.leaf 0))) (.node (.node (.leaf 286019637168259167048) (.leaf 151317264005596772868)) sdZero1))
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf 238222069351292227704))) (.node (.node (.leaf 0) (.leaf (-92352079756073322330))) (.node (.leaf 135192377777627440256) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-140149252387939862850)) (.leaf (-276940313807715305760))) (.node (.leaf (-249844429092177311352)) (.leaf 0))) (.node (.node (.leaf (-35938141008144953042)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 80976579279027069110) (.leaf 0)) (.node (.leaf (-103811044316669091540)) (.leaf 0))) (.node (.node (.leaf 2663510830495640782) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf (-323481283628264693478)) (.leaf (-109448383921963815780)))) (.node (.node (.leaf 74181241477190180027) (.leaf 0)) (.node (.leaf (-198648544762561488906)) (.leaf 0))))
            (.node (.node (.node (.leaf 188057093166716427257) (.leaf (-132976548526213712782))) (.node (.leaf 287863400858843890846) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf 97629036118660141574) (.leaf (-247134651259312824032))) (.node (.leaf 21469041254163289984) (.leaf 0))) (.node (.node (.leaf (-47310976947482369479)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 71204082684778631229) (.leaf 0)) sdZero1) sdZero2)))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 55615231177955566274) (.leaf 0)) (.node (.leaf 14040757928059457316) (.leaf (-845740170097022619720)))) (.node (.node (.leaf 253093919447641370574) (.leaf 0)) (.node (.leaf (-74570854267671852234)) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf 490042399013707937916)) sdZero1) (.node (.node (.leaf (-104216305704053703330)) (.leaf 0)) (.node (.leaf (-17239411302565308494)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-326422541048410538886)) (.leaf 0)) (.node (.leaf 0) (.leaf 552396257363659008440))) (.node (.node (.leaf (-517176855273194567100)) (.leaf (-233856868203472659100))) (.node (.leaf (-65503519477379634692)) (.leaf 0))))
            (.node (.node (.node (.leaf (-126186393795047268956)) (.leaf 12833169874199020112)) sdZero1) (.node (.node (.leaf 54206719247388276368) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 131337023328697364170) (.leaf 440834387002377280468)) (.node (.leaf (-199274823897334039828)) (.leaf 0))) (.node (.node (.leaf (-280232645721790396496)) (.leaf (-497743037098080343020))) sdZero1))
            (.node (.node (.node (.leaf (-45463216889438468884)) (.leaf 190379332205427646080)) (.node (.leaf (-144253770973395718976)) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf 337307073623155938202) (.leaf (-225427261059355249440))) (.node (.leaf 705033265571869037316) (.leaf 0))) (.node (.node (.leaf 296667877627385716928) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-293156972687127671588)) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 1118786363737749333164) (.leaf 0))) (.node (.node (.leaf (-195497801567128429168)) (.leaf 459106052794406134472)) (.node (.leaf (-473511765214913678300)) (.leaf 0))))
            (.node (.node (.node (.leaf (-160179104899538963488)) (.leaf (-427995419081905041280))) (.node (.leaf (-515462672348361307284)) (.leaf 0))) (.node (.node (.leaf 360955529960317744800) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 378852831658468060992)) (.node (.leaf (-371241794862238146932)) (.leaf 0))) (.node (.node (.leaf (-243947198134451000192)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 121096880321340921604) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-42646044783587390668)) (.leaf 0)) (.node (.leaf (-143430279303488519620)) (.leaf 0))) (.node (.node (.leaf 47466978489496815104) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-70258005094537025416)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 103231755517112984016) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))))

def specDual7_c37 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 74519194268709654580) (.leaf 0)) (.node (.leaf (-349194135362729548956)) (.leaf 217551355380068653164))) (.node sdZero1 (.node (.leaf 0) (.leaf 42383764050199163168))))
            (.node (.node sdZero1 (.node (.leaf (-203236690666293394272)) (.leaf 45721100754447081264))) (.node (.node (.leaf 51446113914602497488) (.leaf (-317418543627364935016))) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 558603390661520447744)) sdZero1) (.node (.node (.leaf (-140806509306737712944)) (.leaf (-320491422194022882968))) (.node (.leaf 363688351180696516640) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf (-194081872535133797600))) (.node (.leaf (-41019421350950003880)) (.leaf 0))) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-7318080217880566416)) (.leaf 0)) (.node (.leaf 0) (.leaf (-11602196481713049224)))) (.node (.node (.leaf 77655985049988371040) (.leaf (-172209650077236071064))) (.node (.leaf 132127695789242248248) (.leaf 0))))
            (.node (.node (.node (.leaf 104768051660302709128) (.leaf 121470829715319056920)) sdZero1) (.node (.node (.leaf (-17620679366710072088)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 149337293222365509680) (.leaf (-227631976318107255352))) (.node (.leaf 92874676867305914952) (.leaf 0))) (.node (.node (.leaf 243530506424131513656) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-53762544369940559848)) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 26798500957056862600) (.leaf 315104089313493658284)) sdZero1) (.node (.node (.leaf (-209832227825526590368)) (.leaf (-177529531946106555656))) (.node (.leaf 21304514147639926744) (.leaf 0))))
            (.node (.node (.node (.leaf 88933502019930856272) (.leaf 285525670943589166784)) (.node (.leaf (-57440837179825387488)) (.leaf 0))) (.node (.node (.leaf (-127483859056146891920)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 151143794675994409992) (.leaf 91516097587121891040)) (.node (.leaf 464261394707590253312) (.leaf 0))) (.node (.node (.leaf 146609600914389178304) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-188260017689273597200)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-138608579305347952664)) (.leaf (-208583693809735616576))) (.node (.leaf 111588814498872878224) (.leaf 0))) (.node (.node (.leaf 172916059208200751232) (.leaf 0)) sdZero1))
            sdZero3)
          (.node
            (.node (.node (.node (.leaf (-113878943260864935352)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 91172000191566256100) (.leaf (-42034524931857920572))) (.node (.leaf 329542264893089584700) (.leaf 0))) (.node (.node (.leaf (-8348471496505713792)) (.leaf (-178165754612074129568))) sdZero1))
            (.node (.node (.node (.leaf 127828446993618773976) (.leaf 88012229382927510688)) (.node (.leaf 302140193883239441600) (.leaf 0))) (.node (.node (.leaf (-122080549283255225200)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 7766749814484384784) (.leaf 0)) (.node (.leaf (-86107908435481060592)) (.leaf 0))) (.node (.node (.leaf 35437121148856949840) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-46039911189164603552)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 103871139239738325480) (.leaf (-92574770362447187040))) (.node (.leaf (-10016998116516691472)) (.leaf 0))) (.node (.node (.leaf (-55742388167312160032)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 28245712837647860112) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 80936256325008313160) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-278992832994613933052))) (.node (.leaf (-88947511683357296968)) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-63274043175469482752)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-113923558634096373472)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-25762486382348460672)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

def specDual7_c38 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-7122725164779460156)) (.leaf (-228460410970535237852))) (.node (.leaf 604660414568980151008) (.leaf 0))) (.node sdZero1 (.node (.leaf 0) (.leaf 85076726366542339520))))
            (.node (.node (.node (.leaf 125046353568251247552) (.leaf 0)) (.node (.leaf 0) (.leaf (-100092819505616652064)))) (.node (.node (.leaf 24405435605400736896) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-107235902949533273832)) (.leaf 0)) (.node (.leaf (-317909091504587671648)) (.leaf 0))) (.node (.node (.leaf 15020880583330676080) (.leaf (-327684439640398852576))) (.node (.leaf 140084508320753761408) (.leaf 0))))
            (.node (.node (.node (.leaf (-37256580630340375136)) (.leaf 0)) (.node (.leaf (-241382285447542581632)) (.leaf 0))) (.node (.node (.leaf (-88753657592613513632)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-245478360684355669040)) (.leaf 91966341405787772608)) sdZero1) (.node (.node (.leaf (-280522167764134758480)) (.leaf 242884153474836845728)) (.node (.leaf (-264243933487439136288)) (.leaf 0))))
            (.node (.node (.node (.leaf (-21101606489067469424)) (.leaf 14353419182124871392)) (.node (.leaf (-42439392664204263568)) (.leaf 0))) (.node (.node (.leaf (-84955656192201413728)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 77364806390540903696) (.leaf 54434946316067511168)) (.node (.leaf (-129057768736442984064)) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-51772634426667018240)) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 19069114137282521432) (.leaf 0)) (.node (.leaf 0) (.leaf (-928094438088371108060)))) (.node (.node (.leaf 268552666797611271840) (.leaf 752198987068568574808)) (.node (.leaf (-534036425704100201400)) (.leaf 0))))
            (.node (.node (.node (.leaf (-69135720835289213760)) (.leaf 407272081982828416288)) (.node (.leaf 476219895122559750400) (.leaf 0))) (.node (.node (.leaf (-446673184725943274048)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 3766311506331447040) (.leaf 0)) (.node (.leaf 219386700227061357392) (.leaf 0))) (.node (.node (.leaf 105009047436474393824) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-160043645305745345728)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 107581542326487900512) (.leaf 0)) (.node (.leaf 208988909078847948848) (.leaf 0))) (.node (.node (.leaf 38250676276128714144) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-123932690675935911616)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-12194223790503648528)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-1652170257070131452)) (.leaf 0)) (.node (.leaf 0) (.leaf 277733276639741822404))) (.node (.node (.leaf (-192644141274938999744)) (.leaf (-203296311740809495400))) (.node (.leaf 109835809872533946472) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf 17105738684506884672)) (.node (.leaf (-49229433888145389728)) (.leaf 0))) (.node (.node (.leaf (-63871203316607174176)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 70679302119942976032) (.leaf 0)) (.node (.leaf 160413565423363014352) (.leaf 0))) (.node (.node (.leaf (-37480991401174968256)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 25563671782321674048) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 275189480567904246208)) (.node (.leaf 135040607771258450992) (.leaf 0))) (.node (.node (.leaf (-157167190839579242784)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-31988686218424009376)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-17640028585644139088)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 103105623527300726920) (.leaf (-29733299293057868964))) (.node (.leaf 180038081585643149320) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-27510991377741134848)) (.leaf 0)) sdZero1) sdZero2))
          sdZero4)
        (.node
          (.node
            (.node (.node (.node (.leaf 12664290505457473312) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

def specDual7_c39 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-591705705641673132)) (.leaf 13823927765238251928)) sdZero1) (.node (.node (.leaf 0) (.leaf 50097750596420725088)) sdZero1))
            (.node (.node (.node (.leaf 3949934441797467336) (.leaf 293775412607200790720)) (.node (.leaf (-27914942204457745328)) (.leaf 0))) (.node (.node (.leaf (-293384720565220609184)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 115247975843640154552) (.leaf (-204243774819301117536))) (.node (.leaf (-39256904007955564288)) (.leaf 0))) (.node (.node (.leaf 234713767340580662096) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-44312308113703552768)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 4855014905178035120) (.leaf 68205217742960828768)) sdZero1) (.node (.node (.leaf (-52663800725350138592)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 79001723038965181152) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 39822694017179535936) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 15351795515159679040)) (.node (.leaf (-162524043980756504576)) (.leaf 0))) (.node (.node (.leaf 24860426111220031808) (.leaf 0)) sdZero1))
            sdZero3)
          (.node
            (.node (.node (.node (.leaf 82643462807243995584) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 6902691292400801152) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 29456866044213647788) (.leaf (-228525467434360045696))) (.node (.leaf (-218086661835975483392)) (.leaf 0))) (.node (.node (.leaf 58235999840257360320) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-99362627533569652128)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 30017950006431539008) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 65310199146407592928) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 50528430882735595488) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)))

def specDual7_c40 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-22837722606867165420)) (.leaf 0)) (.node (.leaf 0) (.leaf 187116258623424280456))) (.node sdZero1 (.node (.leaf 302040055205010301412) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf (-492582282715493108760))) sdZero1) (.node (.node (.leaf (-92632293985918268446)) (.leaf 254074220205875824143)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-30877285740561701688)) (.leaf 0)) (.node (.leaf (-102413397861791174968)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-354137611797686638086))) (.node (.leaf 59171404690827653794) (.leaf 0))))
            (.node (.node (.node (.leaf 158645228278294522688) (.leaf 0)) (.node (.leaf 0) (.leaf (-189590927294667649848)))) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-155477416297471097222)) (.leaf 76706101424066848615)) sdZero1) (.node sdZero1 (.node (.leaf 193363722282213893134) (.leaf 205911130158369874134))))
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf 375623089960706436489))) (.node (.node (.leaf (-78075801727754925330)) (.leaf 0)) (.node (.leaf 155733837395509044058) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-79097711764795344326)) (.leaf 148451877468964116259)) sdZero1) (.node (.node (.leaf 0) (.leaf (-13800174423475087198))) (.node (.leaf 123313312793551647590) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf (-9573278510951074785))) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 36521322706363519204) (.leaf 0)) sdZero1) sdZero2)
            (.node (.node sdZero1 (.node (.leaf (-149470112207581698656)) (.leaf 350011850599394157844))) (.node (.node (.leaf 52843159959814402708) (.leaf 0)) (.node (.leaf 255274738687075447672) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-129870548779554741664)) (.leaf 250661451333592634540)) (.node (.leaf 63261244250965385452) (.leaf 0))) (.node (.node (.leaf (-188924806430703364676)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 49780835261529887988) (.leaf 8799966814393453652)) (.node (.leaf (-299836234354330388884)) (.leaf 0))) (.node (.node (.leaf 191927271665901597476) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-65166878831230751996)) (.leaf 0)) (.node (.leaf 0) (.leaf 350714678693174000288))) (.node (.node (.leaf (-800405274205156980)) (.leaf 60996303605297783012)) sdZero1))
            (.node (.node (.node (.leaf (-35963060662740751060)) (.leaf (-74392479679981261560))) (.node (.leaf 195813083378856623556) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-163051970729280615288))) (.node (.leaf (-238707299035000717988)) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf 13258208704288195064) (.leaf 0)) sdZero1) sdZero2)))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 59079710317484098622) (.leaf 0)) (.node (.leaf 463015510148409390758) (.leaf 18652484181503747146))) (.node sdZero1 (.node (.leaf (-273428485128496528808)) (.leaf 0))))
            (.node (.node (.node (.leaf (-73219099365626041128)) (.leaf 48712685889738717720)) (.node (.leaf (-176216212519863136648)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 64596721739477617380)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 96007619178221600958) (.leaf 45042728494032330732)) (.node (.leaf 228133501466282522084) (.leaf 0))) (.node (.node (.leaf (-174385634844754638320)) (.leaf 0)) (.node (.leaf (-235743492056315734436)) (.leaf 0))))
            (.node (.node (.node (.leaf 159552950550797916152) (.leaf (-137816108144549550144))) (.node (.leaf 46735800472647713188) (.leaf 0))) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 80212514984354023758) (.leaf 0)) (.node (.leaf (-90503803580772374156)) (.leaf (-101270079203600003832)))) (.node (.node (.leaf 0) (.leaf 41229724207214309168)) sdZero1))
            (.node (.node (.node (.leaf (-13521609956373202260)) (.leaf 111784997530826974720)) (.node (.leaf (-122680195373501389720)) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-9711632697613073066)) (.leaf 189231635820578870440)) (.node (.leaf 47590313192788361376) (.leaf 0))) (.node (.node (.leaf (-129255874133812486372)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-41483982740206670428)) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-42463840879898206292)) (.leaf (-66470837147958473000))) (.node (.leaf 58283293517698071388) (.leaf 0))) (.node (.node (.leaf (-28399360188421589928)) (.leaf 0)) (.node (.leaf (-65260223554822834256)) (.leaf 0))))
            (.node (.node (.node (.leaf (-249514142299320520828)) (.leaf (-5378097021898817536))) (.node (.leaf (-224236630316684172560)) (.leaf 0))) (.node (.node (.leaf 8148458209515445824) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-22756820681866670664))) (.node (.leaf (-192114575373498078864)) (.leaf 0))) (.node (.node (.leaf (-58245328795046677436)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 48434668305987682076) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 126340722901210001136) (.leaf (-220714005312560405512))) (.node (.leaf 24482854225252864752) (.leaf 0))) (.node (.node (.leaf 53058638969384594016) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-88720898917910487472)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 44111425990879136064) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))))

def specDual7_c41 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 71572082393213604500) (.leaf 0)) (.node (.leaf (-594222635336920464212)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-520356069532408310822))) (.node (.leaf 160852770167398746590) (.leaf 0))))
            (.node (.node (.node (.leaf (-96627343930702376552)) (.leaf 270957844093753466368)) (.node (.leaf (-632310460786198059320)) (.leaf 0))) (.node (.node (.leaf 262820312192389876984) (.leaf 0)) (.node (.leaf (-45570258821485967384)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-145402130492584503064)) (.leaf (-111010935442549389232))) sdZero1) (.node (.node (.leaf 0) (.leaf 221564279298703609360)) (.node (.leaf (-260821189341412051776)) (.leaf 0))))
            (.node (.node (.node (.leaf 1346257766110498488) (.leaf 19002508361172845336)) sdZero1) (.node (.node (.leaf (-106763730911085784600)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-159667153967454956260)) (.leaf 0)) (.node (.leaf 0) (.leaf (-735890427050053128176)))) (.node (.node (.leaf 100164163253942356624) (.leaf 399419584849284865856)) sdZero1))
            (.node (.node (.node (.leaf (-136846735611655108440)) (.leaf 207943830131992615288)) (.node (.leaf (-7231772524881144864)) (.leaf 0))) (.node (.node (.leaf (-297114212296584685272)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 9135885898609742704) (.leaf 375902067633514715240)) (.node (.leaf 111366143104866116424) (.leaf 0))) (.node (.node (.leaf (-156760775527780523560)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-95837584361307876232)) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 185978266320300553976) (.leaf 0)) (.node (.leaf 542780669180089100016) (.leaf 0))) (.node (.node (.leaf (-226699246472790294912)) (.leaf 617101944503428388928)) (.node (.leaf (-843076145260490085584)) (.leaf 0))))
            (.node (.node (.node (.leaf (-57237040806637796608)) (.leaf 150446162696987143648)) (.node (.leaf 241458012300351462304) (.leaf 0))) (.node (.node (.leaf (-256447694880681245424)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 137270490547520396448) (.leaf (-213296845883208070816))) (.node (.leaf 333948373865452577440) (.leaf 0))) (.node (.node (.leaf 129234647435421178720) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-211223124937112357824)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 46339800358744236308) (.leaf (-898801255911624642624))) (.node (.leaf 528439516129597575920) (.leaf 0))) (.node (.node (.leaf 286296338290849953664) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-68217360990297859424)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-41742602381484763408)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 8030828289129320216) (.leaf 146496366219093325874)) (.node (.leaf (-107037299344221380478)) (.leaf 0))) (.node (.node (.leaf (-24141238903202048432)) (.leaf 0)) (.node (.leaf 56387473797953297376) (.leaf 0))))
            (.node (.node (.node (.leaf (-90611089244775579632)) (.leaf (-87262677828708085696))) (.node (.leaf 62319331018360734496) (.leaf 0))) (.node (.node (.leaf 36801684558421351984) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-61972019012492076520)) (.leaf 224672565787276448992)) (.node (.leaf (-27947853979797475728)) (.leaf 0))) (.node (.node (.leaf (-100458132218482519504)) (.leaf 0)) sdZero1))
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-6359812175214320912)) (.leaf 266524048802690346656)) (.node (.leaf 38195458552303521616) (.leaf 0))) (.node (.node (.leaf (-129408149624353314656)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 75358540630145459440) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 44771714864603345120) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-68670356599678433004)) (.leaf 399213934905124017760)) (.node (.leaf (-15111220219590753472)) (.leaf 0))) (.node (.node (.leaf (-104485278212273287488)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 48775395899093627296) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-67952823043035143968)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 42861407898120118592) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

def specDual7_c42 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-19632850266924674388)) (.leaf 0)) (.node (.leaf (-189516808303303195996)) (.leaf 0))) (.node (.node (.leaf (-168315434510210089624)) (.leaf (-83863254015392595474))) (.node (.leaf 131560062463677423594) (.leaf 0))))
            (.node (.node (.node (.leaf (-224413132602281005960)) (.leaf 0)) (.node (.leaf (-33396087796637588704)) (.leaf (-84632885665595037256)))) (.node (.node (.leaf 110013498438927924080) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf (-110479850922945188752)))) (.node (.node (.leaf 0) (.leaf 258146414142772401600)) sdZero1))
            (.node (.node (.node (.leaf 68264433646909813696) (.leaf 35959609059301479520)) (.node (.leaf 188521261443624094544) (.leaf 0))) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-164206895980008356256)) (.leaf 72773002843593553336)) sdZero1) (.node (.node (.leaf 0) (.leaf 152599907200909403584)) sdZero1))
            (.node (.node (.node (.leaf (-159172266225812639184)) (.leaf 0)) (.node (.leaf (-192682736258331767888)) (.leaf 0))) (.node (.node (.leaf (-7528906853717750768)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-139928069489022339496)) (.leaf 180061112801579691648)) (.node (.leaf (-536318412319652853504)) (.leaf 0))) (.node (.node (.leaf (-181253438422164414800)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 139650655174165140432) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 33311269768497238268) (.leaf 0)) (.node (.leaf 182473738385237961496) (.leaf 482041798759596508688))) (.node (.node (.leaf (-85086321616824520144)) (.leaf 10804561529276111504)) sdZero1))
            (.node (.node (.node (.leaf 0) (.leaf (-335388699919997928576))) sdZero1) (.node (.node (.leaf 182842379796895777472) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-127751141520132165892)) (.leaf (-78254398658559574400))) sdZero1) (.node (.node (.leaf (-100456709251868563520)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 40612550173698098160) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 35602517728306963580) (.leaf 0)) (.node (.leaf 235865412171107537792) (.leaf 0))) (.node (.node (.leaf (-61381218777440464320)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-167775882639020045056)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-14967786221993937060)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 100209481612964506680) (.leaf 0)) sdZero1) (.node (.node (.leaf (-211596286012379333872)) (.leaf (-95278998985734917246))) (.node (.leaf (-141020104462062639186)) (.leaf 0))))
            (.node (.node (.node (.leaf (-136873601040268263504)) (.leaf 48365111842038378448)) (.node (.leaf (-75695505724755174568)) (.leaf 0))) (.node (.node (.leaf 7855099693605548592) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-103672801243846864572)) (.leaf 176755350050324643728)) (.node (.leaf 244459351029743164272) (.leaf 0))) (.node (.node (.leaf (-127034600109936743024)) (.leaf 0)) sdZero1))
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 11976806829174268764) (.leaf (-119758630137411846016))) (.node (.leaf 195810589381398093136) (.leaf 0))) (.node (.node (.leaf 75872782017970532528) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 29842441574337683920) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-34829300257631306348)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 21304546139216050384) (.leaf 46225831918832774960)) (.node (.leaf 415736939833796971552) (.leaf 0))) (.node (.node (.leaf 8172479060834685808) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 49383072504150372144) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-50159818672598722464)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 32465719952709617976) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

def specDual7_c43 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 46121000468781200468) (.leaf (-4013261478986385070))) (.node (.leaf 314241799986401637726) (.leaf 0))) (.node (.node (.leaf (-110766169555889361880)) (.leaf (-63826254264382481152))) sdZero1))
            (.node (.node sdZero1 (.node (.leaf (-331124384352348582728)) (.leaf 0))) (.node (.node (.leaf (-19043942810526213744)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-170165089498472006784))) (.node (.leaf (-129784879250894633928)) (.leaf 0))) (.node (.node (.leaf 14175377354110873256) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 24175075116581957160) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-50498076675854842864))) (.node (.leaf (-288608882380758583528)) (.leaf 0))) (.node (.node (.leaf (-46631191082752617936)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-152331362608792772192)) (.leaf 0)) sdZero1) sdZero2))
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-22517390570864431448)) (.leaf (-225344931361604217504))) (.node (.leaf (-153513663062409148816)) (.leaf 0))) (.node (.node (.leaf 121606266913771933120) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-44858250603533361760)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-57004167256005655408)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 70990309103247696808) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-20994771815804555172)) (.leaf (-315006721680403743662))) (.node (.leaf (-378285351958024473290)) (.leaf 0))) (.node (.node (.leaf 46428576941135587120) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-126188545800369860040)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-33555872082688583216)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-2308946272128826304)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-93796784481483318112)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)))

def specDual7_c44 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-29155612900733395244)) (.leaf 0)) sdZero1) (.node (.node (.leaf 0) (.leaf (-497454484751187323726))) sdZero1))
            (.node (.node (.node (.leaf 0) (.leaf 226354390493643988598)) sdZero1) (.node (.node (.leaf 0) (.leaf 246728630451700672303)) (.node (.leaf (-91219519644533763970)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 332954801673583145794)) sdZero1) (.node (.node (.leaf 0) (.leaf (-126648732263686858976))) (.node (.leaf 274998919569332876594) (.leaf 0))))
            (.node (.node (.node (.leaf (-97271518521916634072)) (.leaf (-232279713168784509038))) sdZero1) (.node (.node (.leaf (-816312099822663018)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 108230652096630274804)) sdZero1) (.node (.node (.leaf 35319075283732884338) (.leaf (-106469510434115634996))) (.node (.leaf 243633117273341524278) (.leaf 0))))
            (.node (.node (.node (.leaf 42466434527833739216) (.leaf 0)) sdZero1) (.node (.node (.leaf (-856456094690946440)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node sdZero1 (.node (.leaf (-21583696511429564072)) (.leaf 0))) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf (-136883653698429578752)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 75053130599773682420)) (.node (.leaf (-154689292625907793112)) (.leaf 0))))
            (.node (.node (.node (.leaf 37626938997157251392) (.leaf 211710843484067994320)) (.node (.leaf (-143201095924082252964)) (.leaf 0))) (.node (.node (.leaf (-26754413588021640808)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-40476102491898210680)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-20884061662882809200)) (.leaf 33071296516925822076)) (.node (.leaf (-124404367077272201984)) (.leaf 0))) (.node (.node (.leaf 147230543084602861100) (.leaf 0)) sdZero1))
            sdZero3)
          sdZero4)))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 74479882786004017878) (.leaf 376447884424948634656)) sdZero1) (.node (.node (.leaf 0) (.leaf 81186957629609893672)) sdZero1))
            (.node (.node (.node (.leaf 184818962548790070124) (.leaf (-156131231743831019124))) (.node (.leaf 177202118801420443056) (.leaf 0))) (.node (.node (.leaf 195722105160562889452) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-240360506183248364750)) (.leaf 133138899503842126316)) (.node (.leaf (-77290744155814076852)) (.leaf 0))) (.node (.node (.leaf (-252369766261377707180)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-264288860809915305516)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 188446065649705966546) (.leaf 74563902519644088872)) (.node (.leaf 351760999328927188300) (.leaf 0))) (.node (.node (.leaf 19333429455779908188) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-100364467884811654032)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 269560662323441593994) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-127966162143533273412)) (.leaf 340113498599518806760)) (.node (.leaf 146476380005093076668) (.leaf 0))) (.node (.node (.leaf (-179259986006597333116)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-39430216546470387368)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 95659012064447938728) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-68399419225414980000)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

def specDual7_c45 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf 231978404252942622460))) (.node (.node (.leaf 0) (.leaf 109230132658374817780)) (.node (.leaf (-96952132679117258692)) (.leaf 0))))
            (.node (.node (.node (.leaf 172558019946796046768) (.leaf 30194709387411165984)) (.node (.leaf (-85386423398263750784)) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf 1729129848347461760) (.leaf (-91239506952607900752))) (.node (.leaf 202405668075585479184) (.leaf 0))) (.node (.node (.leaf 36172934318193132928) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 20566479584537868656) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-132590666969871352448))) (.node (.leaf 73041433419511618592) (.leaf 0))) (.node (.node (.leaf (-8118822785455370144)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 52372280592716090352) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 37661630569563810000) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 25853311482700389352) (.leaf 0)) (.node (.leaf 151440523701255653360) (.leaf 0))) (.node (.node (.leaf (-70396008458841041472)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 2216799417751784272) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 37049818962027596816) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-30766338510144347632)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-5118991849360859240)) (.leaf 0)) (.node (.leaf 211739110943182981916) (.leaf 0))) (.node (.node (.leaf 73440998503036382272) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 123332964214163234216) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-18268100162162437544)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 3967292139513654240) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 27567224063538677032) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)))

def specDual7_c46 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-78639349093124568792)) (.leaf 0)) (.node (.leaf 0) (.leaf 2997345433817530428))) (.node (.node (.leaf 54767515788920874912) (.leaf 107858338547595676528)) (.node (.leaf 176327874895873194184) (.leaf 0))))
            (.node (.node (.node (.leaf (-84261195520609535160)) (.leaf (-67393556432577964856))) (.node (.leaf (-112974114409824242416)) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-115770321414155630584)) (.leaf 261332116372439630976)) (.node (.leaf 25668292473445029720) (.leaf 0))) (.node (.node (.leaf (-281665902398813435096)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 96164119247047642696) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 52861523550435274648) (.leaf 84423760814791472872)) (.node (.leaf 117892139553232439304) (.leaf 0))) (.node (.node (.leaf 18708420881921558656) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 8852551099428672832) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 15377713888915510520) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-30138447954443147600)) (.leaf 161654654136206879024)) (.node (.leaf (-20581302872904962344)) (.leaf 0))) (.node (.node (.leaf (-100688201350626191088)) (.leaf 0)) sdZero1))
            sdZero3)
          (.node
            (.node (.node (.node (.leaf (-8113290236034311840)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-48987009213075649952)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 125309504678151766720)) (.node (.leaf 74922850698178577648) (.leaf 0))) (.node (.node (.leaf (-81504024062096389888)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-106894172826544050432)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-12998579608583669680)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-3897151170349300736)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 16108119749305042392) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)))

def specDual7_c47 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            sdZero3
            (.node (.node (.node (.leaf (-39229180752101417560)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-4161960157594388104)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 21324731373725296240) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 34358311168585794016) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-15710149966161468632)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)
      sdZero6))

def specDual7_c48 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 11625330242326952280) (.leaf 235966500977669084788)) sdZero1) (.node (.node (.leaf (-456313459810141022002)) (.leaf (-508689856479729423578))) (.node (.leaf (-112640014882698902866)) (.leaf 0))))
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf (-355299611319938107990)))) (.node (.node (.leaf 0) (.leaf 624371440104816197794)) sdZero1)))
          (.node
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf (-187077658380744359416)))) (.node (.node (.leaf 157954623819171050894) (.leaf 0)) (.node (.leaf 117327159065907537870) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf (-129517221214676276960))) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-21574267710461887926)) (.leaf 0)) sdZero1) (.node (.node (.leaf 73210361528910156261) (.leaf 200144557547752465966)) (.node (.leaf 392559720618818826495) (.leaf 0))))
            (.node (.node sdZero1 (.node (.leaf 387449665453462501985) (.leaf (-174688138926569099574)))) (.node (.node (.leaf (-60484752928179408509)) (.leaf (-94934793051484846312))) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 7944982225471997682) (.leaf 0)) sdZero1) (.node (.node (.leaf (-29845120772569684931)) (.leaf 172689751984495478274)) (.node (.leaf 320091301249228504197) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf 258696961063145525032)) (.node (.leaf (-262877107486190168365)) (.leaf 0))) (.node (.node (.leaf (-99150108750816599297)) (.leaf 0)) sdZero1)))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 13728064727155451224) (.leaf 0)) (.node (.leaf 151608524457023852884) (.leaf (-76310026433529507752)))) (.node (.node (.leaf 318720457088740647504) (.leaf 0)) (.node (.leaf 0) (.leaf 230161923008716289800))))
            (.node (.node sdZero1 (.node (.leaf 142010988791624862380) (.leaf 0))) (.node (.node (.leaf 118622373215999063288) (.leaf 217153270634153258720)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-163616120440395063768)) (.leaf 0)) (.node (.leaf (-280985486527257074184)) (.leaf (-352711693292324870848)))) (.node (.node (.leaf 0) (.leaf 22632181502397386368)) sdZero1))
            (.node (.node (.node (.leaf 21662607338887991344) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-45788148056918455364))) sdZero1) (.node (.node (.leaf 90541505896217819300) (.leaf 155688284882014618044)) (.node (.leaf (-317841889138365502380)) (.leaf 0))))
            (.node (.node (.node (.leaf 19832678165051970080) (.leaf 0)) (.node (.leaf 232165091590901222496) (.leaf 0))) (.node (.node (.leaf 81728325932194917312) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 5447864768485053624) (.leaf 0)) (.node (.leaf (-408662843176560179248)) (.leaf 0))) (.node (.node (.leaf (-79740670431263244448)) (.leaf 0)) sdZero1))
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-310762981926499800664))) (.node (.leaf (-63809804746092171896)) (.leaf 0))) (.node sdZero1 (.node (.leaf (-303193298864160027824)) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf 393015600436827145736)) (.node (.leaf (-65377169539055258544)) (.leaf 0))) (.node (.node (.leaf 40754446327757674680) (.leaf 0)) (.node (.leaf (-21823635891349467024)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-43683532190936515420)) (.leaf 0)) (.node (.leaf 0) (.leaf 635651701460045548136))) (.node (.node (.leaf (-225079182376019093768)) (.leaf (-608411554194196865264))) (.node (.leaf 153587983531279951424) (.leaf 0))))
            (.node (.node (.node (.leaf (-130844498178239900952)) (.leaf 206727047303239283520)) (.node (.leaf (-223418117286443354096)) (.leaf 0))) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 131610559246569496100) (.leaf 0)) (.node (.leaf 31502272003554711976) (.leaf 163140965496959297856))) (.node (.node (.leaf 0) (.leaf 46557884002440896256)) sdZero1))
            (.node (.node (.node (.leaf 0) (.leaf 299754827925005952016)) (.node (.leaf (-207317817619596825088)) (.leaf 0))) (.node (.node (.leaf 10314546757819248784) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 26466222414754189836) (.leaf 540428148859145779760)) (.node (.leaf 518920509097316614704) (.leaf 0))) (.node (.node (.leaf (-159787205952459710192)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-115921027012095996000)) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 13571531809383115392) (.leaf 465300360789990096272)) (.node (.leaf 239059447473237169560) (.leaf 0))) (.node (.node (.leaf 314631566908684754488) (.leaf 0)) (.node (.leaf 150327622071609796704) (.leaf 0))))
            (.node (.node (.node (.leaf (-397774270746336931904)) (.leaf 285520002653083513888)) (.node (.leaf 96108006228500491424) (.leaf 0))) (.node (.node (.leaf (-285818938695544016608)) (.leaf 0)) sdZero1)))
          (.node
            sdZero3
            (.node (.node (.node (.leaf 131295898663105179312) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-704024553281390846528))) (.node (.leaf 64971453198894696736) (.leaf 0))) (.node (.node (.leaf 300959720824177551328) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 111240037480337103520) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-20901475426963262016)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))))

def specDual7_c49 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 256190060118232020772) (.leaf 0)) sdZero1) (.node (.node (.leaf 52480916564984109136) (.leaf 0)) (.node (.leaf 229351138989907443120) (.leaf (-323030870113329585840)))))
            (.node (.node (.node (.leaf (-532658799437487467488)) (.leaf 0)) sdZero1) (.node (.node (.leaf 107523440301391500336) (.leaf 9243924205459933712)) (.node (.leaf (-153984217323011132400)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 81125858136881518400) (.leaf 0)) (.node (.leaf 485838769663575706880) (.leaf 0))) (.node (.node (.leaf (-163018325482053014336)) (.leaf 322561581449061426928)) (.node (.leaf (-469417845352131639440)) (.leaf 0))))
            (.node (.node (.node (.leaf 115883424423455704160) (.leaf 33232761873014897536)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-71568041701924906868)) (.leaf 0)) (.node (.leaf 0) (.leaf (-664114353876603349008)))) (.node (.node (.leaf 0) (.leaf 198309899789693031440)) (.node (.leaf (-397890586571197278032)) (.leaf 0))))
            (.node (.node (.node (.leaf 502232103905601893056) (.leaf 129742336654311642528)) (.node (.leaf 733681191518024646192) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-282729990950655081360)) (.leaf (-260221540976176966656))) (.node (.leaf (-229400285334255933056)) (.leaf 0))) (.node (.node (.leaf 179476986004914274528) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-155597815923971705408)) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 72170812314873200200) (.leaf 0)) (.node (.leaf 0) (.leaf 561790614226520455568))) (.node (.node (.leaf (-260063343499196950464)) (.leaf 230566716455349517552)) (.node (.leaf (-56293850902374525184)) (.leaf 0))))
            (.node (.node (.node (.leaf (-32969125758342641232)) (.leaf 139518619204239535456)) (.node (.leaf (-158160621718926646400)) (.leaf 0))) (.node (.node (.leaf (-41235578646102726576)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 164042191094305581888) (.leaf 100263143915481228992)) sdZero1) (.node (.node (.leaf 80342206607622139136) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 32911935119135523616) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-232109213557366608308)) (.leaf 94979927085855230976)) (.node (.leaf (-21157304600329299344)) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-36753919436570117184)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-89695086844884948464)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 177114133464201269928) (.leaf 0)) (.node (.leaf 0) (.leaf 71580685627906362352))) (.node (.node (.leaf 0) (.leaf (-44448171041620833968))) (.node (.leaf 117832869951877632272) (.leaf 0))))
            (.node (.node (.node (.leaf 204780709168793787248) (.leaf 191061161634037813056)) (.node (.leaf 395837435886301153120) (.leaf 0))) (.node (.node (.leaf (-216096895346769418576)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 217123055174263898544) (.leaf (-84435623758868740640))) (.node (.leaf 244848351629235022704) (.leaf 0))) (.node (.node (.leaf 94207645795152584112) (.leaf 0)) sdZero1))
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 33262165757142676464) (.leaf 24808418039945504800)) (.node (.leaf 114455864692711935472) (.leaf 0))) (.node (.node (.leaf (-140099081481081612320)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 205850005831380030512) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 130642222737878450944) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-49556946225276374468)) (.leaf 3022511182511749344)) (.node (.leaf (-57134712174682070784)) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-96749683785070258976)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-136240652373830224288)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-21252637552098145216)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

def specDual7_c50 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 159707253273391301124) (.leaf 0)) (.node (.leaf 395185420986591768132) (.leaf 0))) (.node sdZero1 (.node (.leaf (-100001459948642415672)) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf (-50554519077286693736))) (.node (.leaf 101048750965601476128) (.leaf 0))) (.node (.node (.leaf 164065017684540807680) (.leaf 274481022754164763744)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 267083808311756879008) (.leaf 0)) (.node (.leaf 0) (.leaf 63193994388037572696))) (.node (.node (.leaf 183457691309274281880) (.leaf (-218752317878580334424))) (.node (.leaf 110702284820588228120) (.leaf 0))))
            (.node (.node (.node (.leaf 59537865836269913880) (.leaf 88753657592613513632)) (.node (.leaf 144947777566381460000) (.leaf 0))) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 63987209064035209976) (.leaf (-205383803320465551400))) (.node (.leaf (-24717522718096417704)) (.leaf 0))) (.node (.node (.leaf 21365638061858959856) (.leaf (-270304753513824324192))) sdZero1))
            (.node (.node (.node (.leaf 200946346750261364448) (.leaf (-64212261299732167232))) (.node (.leaf (-15821045643488976208)) (.leaf 0))) (.node (.node (.leaf 104286149140743146624) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-136581304511707353144)) (.leaf 5167426249687689568)) sdZero1) (.node (.node (.leaf (-69317122116441028512)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 64975977647819725920) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 75345215025357559688) (.leaf 0)) (.node (.leaf 303507706681241953688) (.leaf 149664994786541285488))) (.node (.node (.leaf (-174183635897878457808)) (.leaf 0)) (.node (.leaf (-50805837780859161728)) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf 39401102743114857760)) (.node (.leaf (-328868950050423991456)) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf 220063985826088329952) (.leaf 0)) (.node (.leaf 91460566079271408720) (.leaf 0))) (.node (.node (.leaf 57522752935648405088) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 152455945140655706176) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-123997971727014770368)) (.leaf 0)) (.node (.leaf (-235069218004092084560)) (.leaf 0))) (.node (.node (.leaf (-58226774181737388640)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 136115576850265467968) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 7280810248783714512) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 46604129770803241468) (.leaf (-167893357441827295388))) (.node (.leaf (-101348637461723657292)) (.leaf 0))) (.node (.node (.leaf 29618098844960267760) (.leaf 0)) (.node (.leaf (-174978438543788547072)) (.leaf 0))))
            (.node (.node (.node (.leaf 126626969898792737520) (.leaf (-98095492583434026880))) (.node (.leaf 73163774493765400736) (.leaf 0))) (.node (.node (.leaf 13219760597451082656) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-25934037088012321520)) (.leaf 0)) (.node (.leaf 64424617157134955664) (.leaf 0))) (.node (.node (.leaf (-44133610659632915584)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 42100335437990132992) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 51879699199795219456) (.leaf (-52450139628170134016))) (.node (.leaf 126225602156002435696) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf 2453569944078258496) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 128985033380085019376) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-44340060928998396864)) (.leaf 0)) sdZero1) (.node (.node (.leaf (-22935097931236663872)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 9980520640216789920) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-71305801729176199808)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-38757669888856041632)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

def specDual7_c51 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 62925955903169835828) (.leaf 152424666650999255092)) (.node (.leaf 120402813756412201908) (.leaf 0))) (.node (.node (.leaf (-332411208739996253552)) (.leaf 0)) (.node (.leaf (-235125412251566239712)) (.leaf 0))))
            (.node (.node (.node (.leaf 228833759065903299024) (.leaf 183480372201013718144)) (.node (.leaf 452384200891239498416) (.leaf 0))) (.node (.node (.leaf (-122814365904862773792)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-31811433673413650368)) (.leaf 223673273920672773088)) (.node (.leaf 203022105849594795616) (.leaf 0))) (.node (.node (.leaf (-51659270258612169744)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-66094804651997928000)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 86444615817626688736) (.leaf (-68205217742960828768))) (.node (.leaf 3625031156053080864) (.leaf 0))) (.node (.node (.leaf 72639898630958813088) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-68729331444103682656)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 10001275062922507776) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 24600400296057669952)) (.node (.leaf (-680858862729012544)) (.leaf 0))) (.node (.node (.leaf 16220174321302419584) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-29204036093320982976)) (.leaf 0)) sdZero1) sdZero2))
          sdZero4)
        sdZero5))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 12994730700813258380) (.leaf 90764675547424053700)) (.node (.leaf (-258820895151710657404)) (.leaf 0))) (.node (.node (.leaf 124095975458641651712) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-67935900683299535392)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-20507060573182015808)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 14785188566794038112) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 39077846263715558752) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)))

def specDual7_c52 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-36521691143810193380)) (.leaf 0)) (.node (.leaf 0) (.leaf (-222650572900014855172)))) (.node (.node (.leaf (-80020499572910297848)) (.leaf 0)) (.node (.leaf (-260549209909826600200)) (.leaf 105869386976557479864))))
            (.node (.node (.node (.leaf 199273924533444037448) (.leaf 0)) (.node (.leaf 398881162410854930872) (.leaf 63759573285904643544))) (.node sdZero1 (.node (.leaf 62463155228641769536) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 228551399256161282960) (.leaf 579993934400087122280)) sdZero1) (.node (.node (.leaf (-14745776472107171856)) (.leaf (-403840133036361579688))) (.node (.leaf 137488653521694798592) (.leaf 0))))
            (.node (.node sdZero1 (.node (.leaf (-82615774487688980120)) (.leaf 0))) (.node (.node (.leaf 256309520671456742784) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 62592509915055142760) (.leaf (-321343450850338642016))) sdZero1) (.node (.node (.leaf 79512349593640912240) (.leaf 194077497919975455768)) (.node (.leaf (-276751474404910247224)) (.leaf 0))))
            (.node (.node (.node (.leaf 208292252252387408160) (.leaf 58100076045591075968)) (.node (.leaf 481187260989893794560) (.leaf 0))) (.node (.node (.leaf (-16951552008158264128)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-115103026739880944328)) (.leaf (-246427781743396896896))) (.node (.leaf 166354096200370128480) (.leaf 0))) (.node (.node (.leaf 167056413164583777920) (.leaf 0)) sdZero1))
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 67273980099249407952) (.leaf (-175773588659385601840))) (.node (.leaf 42488834540767054984) (.leaf 0))) (.node (.node (.leaf 309181219927661474896) (.leaf 0)) (.node (.leaf 152375777214933065888) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf 109333092339821557152)) (.node (.leaf (-74102141205082673024)) (.leaf 0))) (.node (.node (.leaf (-31059741414771147744)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 178324845856740284256)) (.node (.leaf (-128289542280858754672)) (.leaf 0))) (.node (.node (.leaf (-90637024237486449152)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 147077570705669050432) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-17198535617366064512)) (.leaf 4621132888422694592)) (.node (.leaf (-255857259473736072816)) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf 86163014626936721760) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-16257773373652367504)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 26507349994532151476) (.leaf 0)) (.node (.leaf (-149426447011200442576)) (.leaf (-319145551103659629920)))) (.node (.node (.leaf 183733445046300510944) (.leaf 26231313024722419296)) sdZero1))
            (.node (.node (.node (.leaf (-60431259820841445376)) (.leaf 71095212310870568288)) (.node (.leaf (-23786861678268590624)) (.leaf 0))) (.node (.node (.leaf (-55386545580984540704)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-64123517087614312240)) (.leaf (-123958493934474182624))) sdZero1) (.node (.node (.leaf 115477302044646991904) (.leaf 0)) sdZero1))
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-1246581021934711856)) (.leaf (-176557789133060064000))) (.node (.leaf (-122268992352755560928)) (.leaf 0))) (.node (.node (.leaf 79797702676702841280) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 18111744383264978208) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-93259495750691181360)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-37121438589663337640)) (.leaf (-233831415871156977536))) sdZero1) (.node (.node (.leaf 168488662874571809984) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 6016308169917647488) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-42542384091216381216)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-9880066192969108320)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

def specDual7_c53 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 55386571927421174804) (.leaf 0)) (.node (.leaf 0) (.leaf (-226303957222988915744)))) (.node (.node (.leaf 20534511223898430832) (.leaf (-17743550767798622720))) (.node (.leaf 816610765460730688) (.leaf 0))))
            (.node (.node (.node (.leaf (-127707395294044729328)) (.leaf 0)) (.node (.leaf (-166171788674745103744)) (.leaf 0))) (.node (.node (.leaf 85717147738374120448) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-127780791773675085760)) (.leaf 102782301278040456416)) (.node (.leaf 2453200591824636512) (.leaf 0))) (.node (.node (.leaf (-37039922560396345984)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 82582479188661765792) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 111905844889994549376)) (.node (.leaf 2359110904186380928) (.leaf 0))) (.node (.node (.leaf (-32899171314874408160)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 12010167296866734816) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-47405489289085174368)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 158013347150240282432)) (.node (.leaf 49180023241760913152) (.leaf 0))) (.node (.node (.leaf (-20439432976047053408)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 53231498372854094240) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 139669563465490848) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-27925266876538222976)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 37646872680247575852) (.leaf 0)) sdZero1) (.node (.node (.leaf 67733272656848678464) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-60683462575776430368)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-20486215745351306640)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 33694015046864073920) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-3022437371674316864)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)))

def specDual7_c54 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 13620896061283157796) (.leaf 444015921494253670124)) sdZero1) (.node (.node (.leaf 0) (.leaf (-207332940192914594264))) sdZero1))
            (.node (.node (.node (.leaf 0) (.leaf (-100369262262821997800))) (.node (.leaf (-651804145564838130416)) (.leaf 0))) (.node (.node (.leaf 180460620190795858688) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node sdZero1 (.node (.leaf (-87843633697591357016)) (.leaf 0))) (.node (.node (.leaf 18483963155183299704) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 47676024164338843384) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 102897793959993721256) (.leaf (-189297641983101292680))) (.node (.leaf (-4965379731497805528)) (.leaf 0))) (.node (.node (.leaf 31119249134969376656) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-67357429191791666688)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-26024050228263796264)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 26316431982178726720) (.leaf (-92376578571598341616))) (.node (.leaf 40886323010332487848) (.leaf 0))) (.node (.node (.leaf 9117610590304772624) (.leaf 0)) sdZero1))
            sdZero3)
          (.node
            (.node (.node (.node (.leaf 23072827354951348832) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        sdZero5))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 10950517601601346972) (.leaf (-99296620587187663680))) (.node (.leaf (-76278818959637057008)) (.leaf 0))) (.node (.node (.leaf 29858214739840543808) (.leaf 0)) sdZero1))
            sdZero3)
          (.node
            (.node (.node (.node (.leaf 26235623824342897968) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        sdZero5)
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-67900844536696109896)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)))

def specDual7_c55 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 51056362848283209580) (.leaf (-73265881684887117312))) sdZero1) (.node (.node (.leaf (-60396421465519605968)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-57661378665104070832)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 83910905991324941744) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-2171505383544756768)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 28826422431916301120) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 34613384590264332516) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)
      sdZero6))

def specDual7_c56 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 11212392364540213148) (.leaf 0)) (.node (.leaf (-238284903723906240226)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 155873886188872555620)) (.node (.leaf 211162047489566997974) (.leaf 0))))
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf (-115748169377227475346)))) (.node sdZero1 (.node (.leaf 84252086405219739132) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 431824921210003034611) (.leaf (-354158238057933666530))) sdZero1) (.node (.node (.leaf 456235232345390793549) (.leaf 0)) (.node (.leaf 203679958612528552660) (.leaf 0))))
            (.node (.node (.node (.leaf (-251703801934065446723)) (.leaf 167891725473638331628)) sdZero1) (.node (.node (.leaf (-45523982306295385621)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 23609291342075125218) (.leaf 0)) (.node (.leaf 209756104397317787830) (.leaf 142079638164206115980))) (.node sdZero1 (.node (.leaf (-96638268066881332392)) (.leaf 0))))
            (.node (.node (.node (.leaf 89396422589639940867) (.leaf 196726932239058357094)) sdZero1) (.node (.node (.leaf 233326387983221131447) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-267539586127120077305)) (.leaf 0)) (.node (.leaf 194386929890494270390) (.leaf 0))) (.node (.node (.leaf (-190552983811012386375)) (.leaf 0)) sdZero1))
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 52670107505318545284) (.leaf 0))) (.node (.node (.leaf 46513231724864247952) (.leaf 428804560036515759944)) (.node (.leaf (-53228946355296947704)) (.leaf 0))))
            (.node (.node (.node (.leaf (-180452953817973984704)) (.leaf 0)) (.node (.leaf (-28465709318047585580)) (.leaf 0))) (.node (.node (.leaf (-199978010021938706056)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-25304230147829277856))) (.node (.leaf (-296939292826588247944)) (.leaf 0))) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-26015753837892128648)) (.leaf 0)) (.node (.leaf 143087447339349877540) (.leaf 0))) (.node (.node (.leaf (-144825981637540146532)) (.leaf 0)) sdZero1))
            sdZero3)
          sdZero4)))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 513264785797852236584)) sdZero1) (.node (.node (.leaf (-43951827905552284736)) (.leaf (-757819954553686366512))) (.node (.leaf 483168103902765029328) (.leaf 0))))
            (.node (.node (.node (.leaf (-186249540218755589416)) (.leaf 0)) (.node (.leaf (-257534761256066543936)) (.leaf 0))) (.node (.node (.leaf (-62327444088035837424)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 298955300565650053192) (.leaf 75181525306866802704)) (.node (.leaf 21658748240470894632) (.leaf 0))) (.node (.node (.leaf 202046330526063900832) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 429465130895714495808) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-56625142226315994344)) (.leaf 263100557548704136272)) (.node (.leaf (-289944121659998095584)) (.leaf 0))) (.node (.node (.leaf (-89862218104389076728)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 229127215277493131472) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-108753421189686548608)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-9100042309089140320)) (.leaf 0)) (.node (.leaf (-608828353766957295808)) (.leaf 0))) (.node (.node (.leaf (-83135125017655181584)) (.leaf 0)) sdZero1))
            sdZero3)
          sdZero4)
        (.node
          (.node
            (.node (.node (.node (.leaf 161583624453265848640) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

def specDual7_c57 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 74647705028679303456) (.leaf (-59985832128381159552)))) (.node (.node (.leaf 49344619051071081680) (.leaf (-41364020546310765104))) sdZero1))
            (.node (.node (.node (.leaf (-241431547078666156400)) (.leaf 166009044368917892496)) (.node (.leaf 48444410409915020272) (.leaf 0))) (.node (.node (.leaf 25639738479425721264) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-231433027736137459040)) (.leaf 190850872233642305072)) (.node (.leaf (-456932760072207988832)) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-35828917703347762336)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 2175727393739661660) (.leaf (-31916246377820463584))) sdZero1) (.node (.node (.leaf (-38893652595730422112)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 87127039183197277920) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-114541745450923028480)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 126667999230217848568) (.leaf 511274604297915634752)) (.node (.leaf (-243469421145933542224)) (.leaf 0))) (.node (.node (.leaf (-104110190532607220832)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 63970959322833688064) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 89881897161104162960) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-104751596018234420340)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-127300223620897227612)) (.leaf 91321518496793609984)) (.node (.leaf (-387179208344426491472)) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf 75596627585138309552) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-25229423869018626800)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 24417163303005103504) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-51177631760828227348)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)))

def specDual7_c58 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 55174248406082206544) (.leaf 0)) (.node (.leaf 0) (.leaf (-322841519393448333488)))) (.node (.node (.leaf 75837937988629057664) (.leaf 257086020614301736896)) sdZero1))
            (.node (.node (.node (.leaf 86069665112424949672) (.leaf 145828181719970894624)) (.node (.leaf 444087922843982104944) (.leaf 0))) (.node (.node (.leaf (-276511470894528331488)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 27220311273178493280) (.leaf (-95240924944115129312))) (.node (.leaf 45578579284447312336) (.leaf 0))) (.node (.node (.leaf 123169413849379017328) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 46912764091556855008) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 56774314638249329664)) (.node (.leaf 37116364734286729152) (.leaf 0))) (.node (.node (.leaf 14462157101469667680) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 50112710533394462672) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-6645561749432478128)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-45435694238684590472)) (.leaf 145181399290394825728)) (.node (.leaf (-15273117531707955568)) (.leaf 0))) (.node (.node (.leaf (-49265694069274251840)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 15891818129562064448) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 60551439001453303584) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-15850394246204494112)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-62215672579255484704))) (.node (.leaf 37261083715838429568) (.leaf 0))) (.node (.node (.leaf 49472618565822124560) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-23759206993364511504)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-54807453319348916224)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-39696062570419772224)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 2056969477533351816) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)))

def specDual7_c59 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-60829338694893407408)) (.leaf 285456482950241963760)) (.node (.leaf 313749203431676815232) (.leaf 0))) (.node (.node (.leaf (-44228275592222275056)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 134161885445054052992) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-73968025578161616304)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 1793106170913904736) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-30673727612467373024)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 14993228654477825880) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)
      sdZero6))

def specDual7_c60 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-5615778239483672704)) (.leaf 0)) sdZero1) (.node (.node (.leaf (-76360588292543697104)) (.leaf 0)) (.node (.leaf 74179480065519690048) (.leaf 0))))
            (.node (.node (.node (.leaf 61045140156481157640) (.leaf 139594729558447078720)) (.node (.leaf 287385066282367131920) (.leaf 0))) (.node (.node (.leaf (-329578943603716093504)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-803202229827624880)) (.leaf (-76977376560288967968))) (.node (.leaf 18634415406528055600) (.leaf 0))) (.node (.node (.leaf 146708684943241717280) (.leaf 0)) sdZero1))
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-14923771870102063248)) (.leaf 66051206979688144704)) (.node (.leaf 84852414382657934352) (.leaf 0))) (.node (.node (.leaf 37644386012057405344) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 107319382081979148864) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-80822756168803099936)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-43091312251033734176)) (.leaf 105456525480050412864)) (.node (.leaf (-120595889892387130528)) (.leaf 0))) (.node (.node (.leaf (-10323653809744809184)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-11012207745891165504)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 23671909667911228832) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-8707149697402470752)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 26376200585172490448) (.leaf 0)) (.node (.leaf 48383511173686893216) (.leaf 0))) (.node (.node (.leaf 3559452894643347008) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 52012121438414866080) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-32787131519566563584)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-9832611610288266720)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 59711821288188320128) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)))

def specDual7_c61 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 3928730703161589896) (.leaf 0)) (.node (.leaf 24259870069124445920) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf 73249969111595531328) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-41278592893594765888)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 30688147956984519232) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 34862323110047394592) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 80904507821086623216) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)
      sdZero6))

def specDual7_c62 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 131925307013842099184) (.leaf 0))) (.node (.node (.leaf (-106437177178706355728)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 276858201607982493560) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 22720268419811433952) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 14546589210894722304) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-16178932108285743488)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 12914246313503701120) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)
      sdZero6))

def specDual7_c63 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-15535205772826656296)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)
      sdZero6)
    sdZero7)

/-- Spectral dual witness ruling out order-7 one-step coboundaries of potential width `≤ 12`. -/
def specDual7 : Vec 14 :=
(.node (.node (.node (.node (.node (.node specDual7_c0 specDual7_c1) (.node specDual7_c2 specDual7_c3)) (.node (.node specDual7_c4 specDual7_c5) (.node specDual7_c6 specDual7_c7))) (.node (.node (.node specDual7_c8 specDual7_c9) (.node specDual7_c10 specDual7_c11)) (.node (.node specDual7_c12 specDual7_c13) (.node specDual7_c14 specDual7_c15)))) (.node (.node (.node (.node specDual7_c16 specDual7_c17) (.node specDual7_c18 specDual7_c19)) (.node (.node specDual7_c20 specDual7_c21) (.node specDual7_c22 specDual7_c23))) (.node (.node (.node specDual7_c24 specDual7_c25) (.node specDual7_c26 specDual7_c27)) (.node (.node specDual7_c28 specDual7_c29) (.node specDual7_c30 specDual7_c31))))) (.node (.node (.node (.node (.node specDual7_c32 specDual7_c33) (.node specDual7_c34 specDual7_c35)) (.node (.node specDual7_c36 specDual7_c37) (.node specDual7_c38 specDual7_c39))) (.node (.node (.node specDual7_c40 specDual7_c41) (.node specDual7_c42 specDual7_c43)) (.node (.node specDual7_c44 specDual7_c45) (.node specDual7_c46 specDual7_c47)))) (.node (.node (.node (.node specDual7_c48 specDual7_c49) (.node specDual7_c50 specDual7_c51)) (.node (.node specDual7_c52 specDual7_c53) (.node specDual7_c54 specDual7_c55))) (.node (.node (.node specDual7_c56 specDual7_c57) (.node specDual7_c58 specDual7_c59)) (.node (.node specDual7_c60 specDual7_c61) (.node specDual7_c62 specDual7_c63))))))

/-- Lower leaf bound check for `specDual7`. -/
theorem specDual7_min_gt : decide (-(B7 : Int) < Vec.minVal specDual7) = true := by
  decide +kernel

/-- Upper leaf bound check for `specDual7`. -/
theorem specDual7_max_lt : decide (Vec.maxVal specDual7 < (B7 : Int)) = true := by
  decide +kernel

/-- All entries of `specDual7` at Hamming weight `≥ 7` vanish. -/
theorem specDual7_high_zero : allHighZero 7 specDual7 = true := by
  decide +kernel

/-- The unit-mask entry of `specDual7` at index `1` is nonzero. -/
theorem specDual7_unit_ne_zero : decide (unitMaskLeaf specDual7 1 ≠ 0) = true := by
  decide +kernel

/-- Packed adjoint kernel check for `specDual7`. -/
theorem specDual7_adj_packed_ok :
    (adjPullPacked dLaneBits 12 (dFwhtPacked B7 specDual7) ==
      adjPadPacked dLaneBits 12 (dFwhtPacked B7 specDual7)) = true := by
  have hcheck : (let pk := dFwhtPacked B7 specDual7
      adjPullPacked dLaneBits 12 pk == adjPadPacked dLaneBits 12 pk) = true := by
    decide +kernel
  exact hcheck

/-- Power-of-two lane bound for `specDual7West`. -/
def B7West : Nat := 2361183241434822606848

def specDual7West_c0 : Vec 8 :=
(.node
    (.node
      (.node
        sdZero5
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf (-1478372790927973911)) (.leaf 2956745581855947822))) (.node (.node (.leaf 0) (.leaf 1478372790927973911)) sdZero1))
            sdZero3)
          (.node
            sdZero3
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf (-1478372790927973911)))) (.node sdZero1 (.node (.leaf 1478372790927973911) (.leaf 0)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 21383718294799114598)) sdZero1) (.node sdZero1 (.node (.leaf (-2861934905628268780)) (.leaf 0))))
            (.node (.node (.node (.leaf (-2978721497048146278)) (.leaf 0)) (.node (.leaf 0) (.leaf (-2124576837977506806)))) sdZero2))
          (.node
            (.node (.node (.node (.leaf 970931250490516970) (.leaf 0)) (.node (.leaf 3065281060768343991) (.leaf (-20660085029833069751)))) (.node sdZero1 (.node (.leaf (-2094349810277827021)) (.leaf (-8484176253431295389)))))
            (.node (.node (.node (.leaf 1963838416173232396) (.leaf 0)) sdZero1) (.node sdZero1 (.node (.leaf 7804494818849647454) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 21975915192198456) (.leaf 0)) (.node (.leaf 8775426069340164424) (.leaf (-35145656107745054608)))) (.node (.node (.leaf 3000697412240344734) (.leaf 0)) sdZero1))
            sdZero3)
          (.node
            (.node (.node (.node (.leaf (-992907165682715426)) (.leaf 0)) sdZero1) (.node (.node (.leaf 0) (.leaf 4803797406609302720)) sdZero1))
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf 2817983075243871868))) (.node sdZero1 (.node (.leaf (-2861934905628268780)) (.leaf 0))))))))
    (.node
      (.node
        (.node
          (.node
            (.node sdZero2 (.node sdZero1 (.node (.leaf (-23884091150860006802)) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf 17152632752651727160)) sdZero1) (.node sdZero1 (.node (.leaf 0) (.leaf (-35417815868883673338))))))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-97562239853344988776))) (.node (.leaf 22538230002351848358) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf 0) (.leaf 5914581843567478538)) (.node (.leaf 31021346100157395206) (.leaf 0))) (.node sdZero1 (.node (.leaf 0) (.leaf 59758510792542767762))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-1449319823275036514)) (.leaf 0)) sdZero1) (.node (.node (.leaf 15519747447936330606) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 0) (.leaf 17302597948786496630)) sdZero1) (.node (.node (.leaf (-11959641558560290062)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-14952604496787758828)) (.leaf 0)) (.node (.leaf 10613780410052131618) (.leaf 0))) (.node (.node (.leaf (-21858064772329266882)) (.leaf 0)) sdZero1))
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 8222938075223596127) (.leaf 41902967721059230898)) sdZero1) (.node (.node (.leaf (-18431690481812623106)) (.leaf (-50943403910443025803))) (.node (.leaf 34951361329684260006) (.leaf 0))))
            (.node (.node (.node (.leaf (-12248926000447648193)) (.leaf 0)) (.node (.leaf (-18554705998593027830)) (.leaf 0))) (.node sdZero1 (.node (.leaf 2776322551827516533) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 14704483310334393085) (.leaf 0)) (.node (.leaf 2229391994616400713) (.leaf (-15945664288472954132)))) sdZero2)
            (.node (.node (.node (.leaf 9695057597683316027) (.leaf 0)) (.node (.leaf 0) (.leaf 21171760170663094075))) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-6773618251948559613)) (.leaf 48957162969310585073)) (.node (.leaf (-9734843849111416183)) (.leaf 0))) (.node (.node (.leaf 5494277460355628258) (.leaf 0)) (.node (.leaf (-8644611933221215996)) (.leaf 3334897789599310749))))
            (.node (.node (.node (.leaf (-20320854755845678839)) (.leaf 0)) (.node (.leaf (-28107690418844129376)) (.leaf 17632509227442307528))) (.node (.node (.leaf 4390842366087129090) (.leaf 0)) (.node (.leaf 18885092301789474613) (.leaf 0)))))
          (.node
            sdZero3
            (.node (.node sdZero1 (.node (.leaf 34906161781975045980) (.leaf 0))) sdZero2))))))

def specDual7West_c1 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf (-15871399318059789416)))) (.node sdZero1 (.node (.leaf 0) (.leaf (-27816603944233986980)))))
            (.node (.node (.node (.leaf 0) (.leaf (-63312021233908786319))) sdZero1) (.node (.node (.leaf 11676095645976925983) (.leaf 0)) (.node (.leaf (-5245240207543748197)) (.leaf 69754334642968002792)))))
          (.node
            (.node (.node (.node (.leaf 20999403544903147426) (.leaf 0)) sdZero1) sdZero2)
            (.node (.node (.node (.leaf (-10297180011205096713)) (.leaf 0)) (.node (.leaf 34538870055693181195) (.leaf (-25577905533680924018)))) (.node sdZero1 (.node (.leaf 0) (.leaf (-20740565096218937270)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 15836304191591244918) (.leaf 0)) (.node (.leaf 0) (.leaf 49848725277889344544))) (.node (.node (.leaf (-16423925065559894852)) (.leaf 0)) (.node (.leaf 13828538333226453268) (.leaf 0))))
            (.node (.node (.node (.leaf 7066886701465792112) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 5037224946478459236) (.leaf 0)) (.node (.leaf 0) (.leaf 9851220349428799322))) sdZero2)
            (.node (.node (.node (.leaf 0) (.leaf 41732652288022809845)) sdZero1) (.node (.node (.leaf 6807288028423464221) (.leaf 0)) (.node (.leaf 5406525926478401488) (.leaf 0)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-17894537031389573542)) (.leaf 0)) sdZero1) (.node (.node (.leaf 0) (.leaf (-42824458213845036198))) sdZero1))
            (.node (.node (.node (.leaf 22014312781901157460) (.leaf 0)) (.node (.leaf 11266684639168362683) (.leaf (-52656135315301181989)))) sdZero2))
          (.node
            (.node sdZero2 (.node (.node (.leaf 19571464374294587281) (.leaf 0)) sdZero1))
            (.node (.node sdZero1 (.node (.leaf (-32268415091862952124)) (.leaf 0))) (.node (.node (.leaf 27529306926854218629) (.leaf 0)) (.node (.leaf 33816536612366308283) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 18504108990245520878) (.leaf 0)) sdZero1) (.node (.node (.leaf 0) (.leaf (-15244609129175298902))) sdZero1))
            (.node (.node (.node (.leaf 18986927774969550029) (.leaf 0)) (.node (.leaf 0) (.leaf 66825597548644767748))) sdZero2))
          (.node
            (.node (.node sdZero1 (.node (.leaf 94153119037457506343) (.leaf 0))) (.node (.node (.leaf 20470751452560369808) (.leaf 151576553781646157304)) (.node (.leaf (-33673941498929376716)) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf 166738665717258717327)) (.node (.leaf (-71124640605601148271)) (.leaf 0))) sdZero2)))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf (-30340870814454907393)) (.leaf (-44144245030690747536)))) sdZero2)
            (.node (.node (.node (.leaf 23392765384041931401) (.leaf 0)) sdZero1) (.node (.node (.leaf 0) (.leaf (-77181527621818869659))) (.node (.leaf 8145533449217342541) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 2891481287140711287) (.leaf 0)) (.node (.leaf 7353202603450394910) (.leaf 0))) (.node (.node (.leaf (-44313508857543245957)) (.leaf 0)) (.node (.leaf 28573263026129678500) (.leaf 0))))
            (.node (.node (.node (.leaf (-40879146739450198359)) (.leaf 0)) (.node (.leaf (-58338797014677040787)) (.leaf (-51843558956341984979)))) (.node (.node (.leaf 13267200187357646796) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-3454909020180677717)) (.leaf 0)) sdZero1) sdZero2)
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf 146818945213495413954))) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-4624279601204232290)) (.leaf 0)) (.node (.leaf 0) (.leaf 24232491831427128372))) (.node (.node (.leaf (-24508667531906813459)) (.leaf 0)) (.node (.leaf (-38664734906292584785)) (.leaf 0))))
            (.node (.node (.node (.leaf 3165294864012438525) (.leaf 28588155541479710102)) sdZero1) (.node (.node (.leaf 3662922949035251104) (.leaf 0)) sdZero1)))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 17894537031389573542) (.leaf 0)) (.node (.leaf 0) (.leaf 26498868401282032787))) (.node (.node (.leaf (-18953295669653882161)) (.leaf 0)) (.node (.leaf 27855557759212803932) (.leaf (-31800999159255636875)))))
            (.node (.node sdZero1 (.node (.leaf 32425715515990561423) (.leaf (-81125381219309614817)))) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-9379942693672085944)) (.leaf 0)) (.node (.leaf 27583976461492728961) (.leaf 36779010266389254834))) (.node (.node (.leaf (-5092329102768462486)) (.leaf 22100797706294727954)) sdZero1))
            (.node (.node (.node (.leaf 0) (.leaf 24340762837793307177)) (.node (.leaf 56164759708772908244) (.leaf 0))) (.node (.node (.leaf (-7868031751384164700)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 8856868215170310716) (.leaf 0)) sdZero1) (.node (.node (.leaf 0) (.leaf (-59092691866609163488))) (.node (.leaf 35547893015381094830) (.leaf 0))))
            (.node (.node (.node (.leaf 4631637201494970795) (.leaf 0)) (.node (.leaf 23458439282790134336) (.leaf 0))) (.node (.node (.leaf (-30250336030944620101)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 12333752889697644274) (.leaf 0)) sdZero1) sdZero2)
            (.node (.node (.node (.leaf (-14319457487382211026)) (.leaf 0)) sdZero1) sdZero2))))))

def specDual7West_c2 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node sdZero2 (.node (.node (.leaf (-65122280750814444192)) (.leaf 0)) (.node (.leaf (-103065039651368004364)) (.leaf 209057338731928307019))))
            (.node (.node (.node (.leaf (-4609195971598744391)) (.leaf 0)) sdZero1) (.node (.node (.leaf 75437158900494953879) (.leaf 421803905133923046001)) (.node (.leaf (-132653357982025144425)) (.leaf 0)))))
          (.node
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf 32789534168872000008))) (.node (.node (.leaf (-25594654908867420898)) (.leaf 0)) (.node (.leaf (-57034642573765421880)) (.leaf (-70916725215133106849)))))
            (.node (.node (.node (.leaf (-9273445284446286529)) (.leaf (-77229252978090722104))) sdZero1) (.node (.node (.leaf 0) (.leaf 250122297867014574979)) (.node (.leaf 98984268826096836307) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-24569328012194775527))) (.node (.leaf 76045880577723899276) (.leaf 0))) (.node (.node (.leaf (-10766535432282533346)) (.leaf (-135856434783508620043))) sdZero1))
            (.node (.node (.node (.leaf (-629335828396378012)) (.leaf 0)) sdZero1) (.node (.node (.leaf 0) (.leaf 417129522622757655780)) (.node (.leaf (-23313598482163575155)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 4695164001478585486) (.leaf 160011162570854173872)) sdZero1) (.node (.node (.leaf (-14712067227227661035)) (.leaf 0)) (.node (.leaf 77050855859978232172) (.leaf 0))))
            (.node (.node (.node (.leaf (-53008191437439932)) (.leaf 0)) (.node (.leaf 0) (.leaf 242795327473238091608))) (.node sdZero1 (.node (.leaf (-43030923893019527963)) (.leaf 0)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-6853447680116854631)) (.leaf 0)) (.node (.leaf 0) (.leaf (-83626339961586991958)))) (.node (.node (.leaf 26203563362154161140) (.leaf (-137171674198666038765))) sdZero1))
            (.node (.node (.node (.leaf (-11582770741653482647)) (.leaf 0)) sdZero1) (.node (.node (.leaf 4351431777826851049) (.leaf 0)) (.node (.leaf (-89035981144084694140)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-13319821112088591562)) (.leaf 120021449033078080391)) (.node (.leaf (-94179241778639412832)) (.leaf 0))) (.node (.node (.leaf 37914125460057488305) (.leaf (-181888421806672737296))) sdZero1))
            (.node (.node (.node (.leaf 19198826354273858405) (.leaf 0)) sdZero1) (.node (.node (.leaf 242834298050739160) (.leaf (-53194984263484786464))) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-15326379512952556551)) (.leaf 0)) (.node (.leaf 0) (.leaf (-145877239890294506969)))) (.node sdZero1 (.node (.leaf (-53938428793446860516)) (.leaf (-9895964970675094766)))))
            (.node (.node (.node (.leaf (-9257481332416572906)) (.leaf 0)) (.node (.leaf 0) (.leaf (-232277239942061787842)))) (.node (.node (.leaf (-44233822213065808596)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 31292910544900275742) (.leaf 0)) (.node (.leaf 61549272603739785062) (.leaf 96493936819764352549))) (.node (.node (.leaf (-24334742726329883965)) (.leaf 0)) (.node (.leaf (-8266173460745849129)) (.leaf 0))))
            (.node (.node sdZero1 (.node (.leaf (-4347517283522910122)) (.leaf 0))) (.node (.node (.leaf 17329612967401040930) (.leaf 0)) sdZero1))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 415777347221312488235)) (.node (.leaf (-129335941790022332212)) (.leaf 0))) (.node (.node (.leaf (-2712101832778711264)) (.leaf 0)) (.node (.leaf 0) (.leaf 146362149123977822795))))
            (.node (.node (.node (.leaf 0) (.leaf 328435792913584648095)) sdZero1) (.node (.node (.leaf (-27217614835533768992)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-14906663316720609273)) (.leaf 184885551077056538937)) sdZero1) (.node (.node (.leaf 14448263545358182189) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-26476465526982367423)) (.leaf 0)) (.node (.leaf (-160142989244120398071)) (.leaf 103913070150496341466))) (.node (.node (.leaf 25524270856600431046) (.leaf 0)) (.node (.leaf (-128040849877229018)) (.leaf 0))))))
        (.node
          (.node
            (.node sdZero2 (.node (.node (.leaf (-1272941796863782839)) (.leaf 90486161523820865627)) (.node (.leaf (-39902350119632728274)) (.leaf 0))))
            (.node (.node (.node (.leaf 13874263798705501073) (.leaf 0)) (.node (.leaf 48092086335962147162) (.leaf 0))) (.node (.node (.leaf (-33227494889270080192)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 5754626490500381085) (.leaf 0)) (.node (.leaf (-90424490481928610643)) (.leaf (-62914907167413245085)))) (.node (.node (.leaf (-17886009867338084390)) (.leaf 260158059987351836095)) (.node (.leaf 168534998141274789186) (.leaf 0))))
            (.node (.node (.node (.leaf 11219356961223431330) (.leaf 409766050614648833163)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-15109714423780808497)) (.leaf 0)) (.node (.leaf (-67316867419118538342)) (.leaf (-309515788142860595287)))) (.node sdZero1 (.node (.leaf (-16851833503786050287)) (.leaf (-47618835740024527302)))))
            (.node (.node (.node (.leaf (-5890764325126632911)) (.leaf 0)) sdZero1) (.node (.node (.leaf (-18021647870042510550)) (.leaf (-233965529325826208206))) (.node (.leaf 12590129813823697678) (.leaf 0)))))
          (.node
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf 61001516392864829409))) (.node (.node (.leaf (-36043799388590736409)) (.leaf 0)) (.node (.leaf 65276898297569862338) (.leaf 0))))
            (.node (.node (.node (.leaf (-21393359032714528159)) (.leaf (-85629028990990497234))) (.node (.leaf 7163154945944902911) (.leaf 0))) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 41026151293595863270) (.leaf 0)) sdZero1) (.node (.node (.leaf 0) (.leaf 26962309253538261241)) (.node (.leaf (-77219878556959384506)) (.leaf 0))))
            (.node (.node (.node (.leaf 6456479242476394593) (.leaf 0)) sdZero1) (.node (.node (.leaf (-56958899172636032978)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-754465014289839823)) (.leaf (-83242481280364429245))) (.node (.leaf (-53539986020693641163)) (.leaf 0))) (.node (.node (.leaf (-20306752727546239160)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 33916275799372545125) (.leaf 0)) sdZero1) sdZero2))))))

def specDual7West_c3 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 10981581051948831564) (.leaf 0)) sdZero1) (.node (.node (.leaf (-63499319133163919935)) (.leaf 0)) (.node (.leaf 45782627626366834342) (.leaf (-45020570548816073922)))))
            (.node (.node (.node (.leaf 7929286517136151182) (.leaf 0)) (.node (.leaf 50523231415055449532) (.leaf (-58984275359518192151)))) (.node (.node (.leaf (-18967372857269866729)) (.leaf 122611618904061071788)) sdZero1)))
          (.node
            (.node sdZero2 (.node (.node (.leaf 4650512663169947160) (.leaf 252765150007262075737)) sdZero1))
            (.node (.node (.node (.leaf 17874374147122902327) (.leaf 182809782414999977618)) (.node (.leaf 78554179254984191621) (.leaf 0))) (.node (.node (.leaf (-13993996636296974373)) (.leaf 182920869247121961418)) (.node (.leaf (-108026786576921655523)) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-24041173529440995881)) (.leaf 0)) sdZero1) (.node (.node (.leaf (-33093975715333412080)) (.leaf (-2016554713150942051))) (.node (.leaf (-7008306189619247465)) (.leaf 0))))
            (.node (.node (.node (.leaf (-7654091229445299434)) (.leaf (-138906713232294303712))) (.node (.leaf 37277679583260145898) (.leaf 0))) sdZero2))
          (.node
            (.node (.node sdZero1 (.node (.leaf 13395498680640328780) (.leaf 0))) (.node (.node (.leaf (-1462700397752276978)) (.leaf 0)) (.node (.leaf 2347487474113132482) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf (-117276649128743258853))) sdZero1) (.node (.node (.leaf (-2350547115924147598)) (.leaf 0)) sdZero1)))))
      (.node
        (.node
          (.node
            (.node sdZero2 (.node (.node (.leaf (-3786599353665676218)) (.leaf 231952324680309487210)) (.node (.leaf 36281241564686325028) (.leaf 0))))
            (.node (.node (.node (.leaf (-19117330025038834375)) (.leaf (-74943370197333873394))) sdZero1) (.node (.node (.leaf 13778431378470444446) (.leaf 0)) (.node (.leaf (-32819576412156903143)) (.leaf 0)))))
          (.node
            (.node sdZero2 (.node sdZero1 (.node (.leaf 23211497231421659579) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf (-160461839356785934068))) (.node (.leaf (-29388490333973325987)) (.leaf 0))) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 11324205429544251178) (.leaf 0)) (.node (.leaf 34946506238784253377) (.leaf (-40739818942075289215)))) (.node (.node (.leaf 54068297472682554525) (.leaf 158329394561998267539)) sdZero1))
            (.node (.node (.node (.leaf (-10106617378690197016)) (.leaf 0)) sdZero1) (.node (.node (.leaf 2394906284063994854) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-7273600225907720267)) (.leaf 0)) (.node (.leaf 69184656544773707274) (.leaf 0))) (.node (.node (.leaf (-10473210138914063953)) (.leaf 0)) sdZero1))
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-10981581051948831564)) (.leaf 0)) sdZero1) (.node (.node (.leaf (-46508813760116257399)) (.leaf (-212554792233903758730))) (.node (.leaf 123824931137691033764) (.leaf 0))))
            (.node (.node (.node (.leaf 6820917604452530821) (.leaf 0)) sdZero1) (.node (.node (.leaf (-28685527844668649941)) (.leaf 0)) (.node (.leaf (-13509514865925928022)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-8285133312941195086)) (.leaf 84827274712198855996)) sdZero1) sdZero2)
            (.node (.node (.node (.leaf (-39779097773044357710)) (.leaf 0)) sdZero1) (.node (.node (.leaf (-40307758098903275002)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf 140929168687225135290))) (.node (.node (.leaf 15427534468103872251) (.leaf (-210600190065605861236))) (.node (.leaf 57903126120787302106) (.leaf 0))))
            (.node (.node (.node (.leaf 24776183036017960065) (.leaf 0)) (.node (.leaf (-72350572613355882638)) (.leaf 0))) (.node (.node (.leaf 17613725969155427761) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 4404860362779258905) (.leaf 0)) (.node (.leaf 20848314188772451003) (.leaf 0))) (.node (.node (.leaf (-7085520382830324781)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 11594061212035128341) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf 269165059733248468457))) (.node (.node (.leaf (-16342869419285646978)) (.leaf 84940054572321247167)) sdZero1))
            (.node (.node (.node (.leaf (-11245829494393794454)) (.leaf 0)) (.node (.leaf 11499945557289819052) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf 5785604432178538462) (.leaf 0)) (.node (.leaf (-56552895478254940052)) (.leaf 0))) (.node (.node (.leaf 4676399427927292318) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 7572122207610723405) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-10764915962777083510)) (.leaf 0)) (.node (.leaf 133367022918663936480) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-17275576273730185872)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 18392679990216144125) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))))

def specDual7West_c4 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-348998189713968998701))) (.node (.leaf 100800460928988866124) (.leaf 0))) (.node (.node (.leaf (-159667554122658555575)) (.leaf (-73946029070592605986))) (.node (.leaf (-38730876280803953334)) (.leaf 0))))
            (.node (.node (.node (.leaf 42651315855679838992) (.leaf 0)) (.node (.leaf (-50564031782924436189)) (.leaf (-97426148820821506033)))) (.node (.node (.leaf 91417221592226004472) (.leaf 0)) (.node (.leaf (-26566960805037142946)) (.leaf (-41582511927527765150))))))
          (.node
            (.node (.node (.node (.leaf 47657444869115688347) (.leaf 0)) (.node (.leaf (-27104449994405351766)) (.leaf 154423410172814075492))) (.node (.node (.leaf 109519602544524815567) (.leaf 0)) (.node (.leaf (-52859887749653009215)) (.leaf 363956426155751959644))))
            (.node (.node (.node (.leaf (-33227959319529276861)) (.leaf 0)) (.node (.leaf 170872847638486694960) (.leaf 0))) (.node (.node (.leaf 9960424928435521741) (.leaf 0)) (.node (.leaf (-111881791006234829759)) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-56956419408438909875)) (.leaf 428797477100387367022)) (.node (.leaf 333052296335295471) (.leaf 0))) (.node (.node (.leaf 23030884930720057847) (.leaf 0)) (.node (.leaf (-101060619818343570413)) (.leaf 0))))
            (.node (.node (.node (.leaf (-3973958302941689999)) (.leaf 0)) sdZero1) (.node (.node (.leaf (-12643996892335984341)) (.leaf (-131717074878358295006))) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-13333587878540818620)) (.leaf (-117799044662880719739))) sdZero1) (.node (.node (.leaf 19999266467476868338) (.leaf 0)) (.node (.leaf 0) (.leaf (-185367160014303358903)))))
            (.node (.node (.node (.leaf 0) (.leaf (-445561093905254313666))) (.node (.leaf 74588279718820986275) (.leaf 0))) (.node (.node (.leaf 8879343889201550090) (.leaf 0)) (.node (.leaf 71275749286562707734) (.leaf 0)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-2086214858829411633)) (.leaf (-83216880831519335522))) sdZero1) (.node (.node (.leaf 0) (.leaf 119078472023202094311)) sdZero1))
            (.node (.node (.node (.leaf (-34411416592358933582)) (.leaf 0)) (.node (.leaf 2011419397115384864) (.leaf 37893725841409589025))) (.node (.node (.leaf (-5169837326096024847)) (.leaf 0)) (.node (.leaf 0) (.leaf (-25082260897697607514))))))
          (.node
            (.node (.node sdZero1 (.node (.leaf (-21623802744954411112)) (.leaf (-241087735635587620054)))) (.node (.node (.leaf 0) (.leaf (-36547839268290816446))) (.node (.leaf (-85136885918296658367)) (.leaf 0))))
            (.node (.node (.node (.leaf 29740233333888715723) (.leaf 0)) sdZero1) (.node (.node (.leaf 15757173721279703486) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-926230556723828367)) (.leaf 0)) (.node (.leaf 14245197814576305697) (.leaf (-101430592868993129907)))) (.node (.node (.leaf (-10751815611648251195)) (.leaf (-134677630834586673120))) (.node (.leaf 30515327558345068602) (.leaf 0))))
            (.node (.node (.node (.leaf 5615963752596332253) (.leaf (-26894598595547625809))) sdZero1) (.node (.node (.leaf (-53177044492317801064)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-633780121542161092)) (.leaf 0)) (.node (.leaf (-37367700333034032878)) (.leaf (-227505998387225426101)))) (.node (.node (.leaf (-16962716170272188777)) (.leaf (-29144231403658775868))) sdZero1))
            (.node (.node (.node (.leaf 6184474751018711354) (.leaf 59715806161064728135)) sdZero1) (.node (.node (.leaf 4024061819224769834) (.leaf 0)) sdZero1))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 928020351869624018) (.leaf 0)) (.node (.leaf 238106594951727959512) (.leaf (-451912120222833980222)))) (.node (.node (.leaf 0) (.leaf (-81915378211071193041))) sdZero1))
            (.node (.node (.node (.leaf 25548516419356138142) (.leaf (-118563420493165260747))) (.node (.leaf 56453547772200297069) (.leaf 0))) (.node (.node (.leaf 12412494251739023061) (.leaf 0)) (.node (.leaf 5375098228586376707) (.leaf 382956506602370253221)))))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 440697969065603892841)) (.node (.leaf (-61403829175027133008)) (.leaf 0))) (.node (.node (.leaf 25900295072125734406) (.leaf 0)) (.node (.leaf 36591007751938867738) (.leaf 427763298485685001798))))
            (.node (.node (.node (.leaf (-15526125011518931907)) (.leaf 446091462160444995424)) (.node (.leaf 124327770296730995044) (.leaf 0))) (.node (.node (.leaf (-10241921425726438231)) (.leaf 0)) (.node (.leaf (-7013244737663781755)) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-1003390506040075155)) (.leaf 0)) (.node (.leaf 66271822558667356728) (.leaf 339650462354441479176))) (.node (.node (.leaf 12072892627938819547) (.leaf (-192923561422237986907))) (.node (.leaf (-834492951458061133)) (.leaf 0))))
            (.node (.node (.node (.leaf 13294803899658591141) (.leaf 0)) (.node (.leaf 47963353493601282085) (.leaf (-210041790776482686899)))) (.node (.node (.leaf 25295033138987733959) (.leaf 82330869923729465578)) (.node (.leaf (-137588663451573686435)) (.leaf 0)))))
          (.node
            (.node (.node sdZero1 (.node (.leaf (-32699881498667347808)) (.leaf 202010079166774628790))) (.node (.node (.leaf 26281708415366849937) (.leaf 0)) (.node (.leaf (-41144249697507882802)) (.leaf 0))))
            (.node (.node (.node (.leaf (-37492961454087138635)) (.leaf (-171340005078213045719))) sdZero1) (.node (.node (.leaf (-16039735268997726454)) (.leaf 0)) sdZero1)))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-3451279105963271413)) (.leaf 0)) (.node (.leaf 0) (.leaf 25859316819779526926))) (.node (.node (.leaf 502929064172021145) (.leaf 55195575578658975231)) sdZero1))
            (.node (.node (.node (.leaf 0) (.leaf 174961000634666313204)) sdZero1) (.node (.node (.leaf 14596899335987146771) (.leaf 0)) (.node (.leaf (-6069008681650430674)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 11414329339986444549) (.leaf 0)) (.node (.leaf 99213950278443665304) (.leaf 0))) (.node (.node (.leaf 49703317313349567546) (.leaf 283292569812744184904)) (.node (.leaf (-192347963068181531812)) (.leaf 0))))
            (.node (.node (.node (.leaf 14925969620638250019) (.leaf 0)) (.node (.leaf (-213721750411358920023)) (.leaf 0))) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-17412418258012792785)) (.leaf 0)) (.node (.leaf (-102194750977378758577)) (.leaf 0))) (.node (.node (.leaf (-10852211042332914463)) (.leaf 23010941644020518473)) (.node (.leaf (-80194529582879173143)) (.leaf 0))))
            (.node (.node (.node (.leaf 12035336002878305235) (.leaf 0)) (.node (.leaf 24872790447976450661) (.leaf 0))) (.node (.node (.leaf 18301296672624750263) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-44862252565573952954)) (.leaf 357183140146906300774)) (.node (.leaf (-16638542225065394566)) (.leaf 0))) (.node (.node (.leaf (-18590537199150270815)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-4165030911944753359)) (.leaf 0)) sdZero1) sdZero2))))))

def specDual7West_c5 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-15642957247797242046)) (.leaf (-295891568624139039257))) (.node (.leaf 256204383667855958574) (.leaf 0))) (.node (.node (.leaf 82523860998188896756) (.leaf 0)) (.node (.leaf (-11945968911833976545)) (.leaf 0))))
            (.node (.node (.node (.leaf (-14610122134897716992)) (.leaf 0)) (.node (.leaf (-80075769716201748056)) (.leaf (-197408372204279996191)))) (.node sdZero1 (.node (.leaf (-87439393692550077495)) (.leaf 124705625948526256796)))))
          (.node
            (.node (.node (.node (.leaf 6870666917122931589) (.leaf 0)) (.node (.leaf (-16931478826048604168)) (.leaf 0))) (.node (.node (.leaf (-16053532837481290872)) (.leaf (-454529256439023198873))) (.node (.leaf 46883149879270734871) (.leaf 0))))
            (.node (.node (.node (.leaf 3946398291664343392) (.leaf (-99018797372279918672))) sdZero1) (.node (.node (.leaf 2541446006268838526) (.leaf (-45409439771387800398))) (.node (.leaf (-32548820186920359899)) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-529366904335391144640))) sdZero1) (.node (.node (.leaf (-30707455466178113139)) (.leaf 167864388481104403601)) sdZero1))
            (.node (.node (.node (.leaf (-15768021569413178504)) (.leaf 0)) (.node (.leaf (-96658632345019571320)) (.leaf (-5835453229746429006)))) (.node (.node (.leaf (-8535083623080421522)) (.leaf 0)) (.node (.leaf 21461802344961709739) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-27643553573373215990)) (.leaf 0)) (.node (.leaf 0) (.leaf 88265318710140756743))) (.node (.node (.leaf (-15910037289790719285)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 2154844452392831493) (.leaf 0)) (.node (.leaf 58184250797162528551) (.leaf 0))) (.node (.node (.leaf 14388479709827245323) (.leaf 0)) sdZero1)))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 9522247913856590006) (.leaf (-269784755864203292778))) sdZero1) (.node (.node (.leaf 37517970689653089015) (.leaf 10246152837680763549)) (.node (.leaf (-15599989306780863514)) (.leaf 0))))
            (.node (.node (.node (.leaf (-9851956151888181428)) (.leaf 0)) (.node (.leaf (-35283101210496513192)) (.leaf 293447827970455348068))) sdZero2))
          (.node
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf 590173355570003211155))) (.node (.node (.leaf (-9349018984970372605)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-15584578001775434890)) (.leaf 217385943440300902405)) sdZero1) (.node (.node (.leaf (-28368831713032530839)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 33547062912155666709) (.leaf 0)) (.node (.leaf 0) (.leaf 511819429134216249586))) (.node (.node (.leaf 4214688977160887939) (.leaf (-285454292432059922170))) sdZero1))
            (.node (.node (.node (.leaf (-5259458961942434157)) (.leaf 0)) (.node (.leaf (-66785855209913621367)) (.leaf 0))) (.node (.node (.leaf (-34769157432766724861)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-25103380071524283500)) (.leaf 0)) (.node (.leaf 64392201674092878341) (.leaf 0))) (.node (.node (.leaf (-85140152943748973850)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 2032351577927002844) (.leaf 0)) sdZero1) sdZero2)))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 2361182632703044346) (.leaf 0)) sdZero1) (.node (.node (.leaf (-25147670807449651309)) (.leaf 343126850560101382829)) (.node (.leaf (-11510210030795668753)) (.leaf 0))))
            (.node (.node (.node (.leaf (-9969976745784893663)) (.leaf 0)) sdZero1) (.node (.node (.leaf (-11588505782506716658)) (.leaf 0)) (.node (.leaf 14552060577494619428) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-31890250833025023534)) (.leaf 0)) sdZero1) (.node (.node (.leaf 5399017786392549120) (.leaf 111559716192348571206)) (.node (.leaf 39983725115310556873) (.leaf 0))))
            (.node (.node (.node (.leaf (-17947477088421392631)) (.leaf 0)) (.node (.leaf 36242255967035031718) (.leaf 0))) sdZero2)))
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf (-49922828789675033163)) (.leaf (-165520773822631808515)))) (.node sdZero1 (.node (.leaf 26510842723171754869) (.leaf 0))))
            (.node (.node (.node (.leaf 21536241498309935247) (.leaf 268965902547038067654)) (.node (.leaf 50562297111538046594) (.leaf 0))) (.node (.node (.leaf 15555093670441425050) (.leaf 0)) sdZero1)))
          (.node
            (.node sdZero2 (.node (.node (.leaf (-3516679252112992660)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-7512181243535720351)) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf (-14512600287680534780)) (.leaf 46826336162389666970))) (.node (.node (.leaf (-51113725651354293131)) (.leaf 0)) (.node (.leaf 144940853712350081390) (.leaf 0))))
            (.node (.node (.node (.leaf 16764162280962721275) (.leaf 0)) (.node (.leaf 78695128074994273665) (.leaf 0))) (.node (.node (.leaf 6658408926468292279) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-36108316915991823109)) (.leaf 0)) (.node (.leaf (-46437248166278924167)) (.leaf 0))) (.node (.node (.leaf 27264912252200572310) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-25888377894437954607)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-2353295522098071599)) (.leaf 63980008727348602159)) (.node (.leaf (-90367155032877472390)) (.leaf 0))) (.node (.node (.leaf (-3396711877895702451)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-2441014404466560750)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 18067577494589527118) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))))

def specDual7West_c6 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 17158458183561118405) (.leaf 0)) sdZero1) (.node (.node (.leaf 16448234904134253061) (.leaf (-212507917618398461785))) (.node (.leaf 162261925300333063452) (.leaf 0))))
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf (-206254322834618143130)))) (.node sdZero1 (.node (.leaf (-225786300243708558366)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 7039415077351574737) (.leaf 0)) (.node (.leaf 0) (.leaf (-8964617911918181346)))) (.node (.node (.leaf 56623577941983432571) (.leaf 0)) (.node (.leaf 12716186006689216852) (.leaf 0))))
            (.node (.node (.node (.leaf 916794709717123574) (.leaf (-70093177483143312859))) (.node (.leaf 127563602765733152467) (.leaf 0))) (.node (.node (.leaf (-26082307195719233650)) (.leaf (-104376927665279046673))) (.node (.leaf (-151035482953398028582)) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-7351213312814766216)) (.leaf 0)) (.node (.leaf 0) (.leaf 337365780014756755531))) (.node (.node (.leaf 0) (.leaf (-19461351565404087748))) (.node (.leaf (-53812935061030166912)) (.leaf 0))))
            (.node (.node (.node (.leaf (-33077435627155031124)) (.leaf 155531043643657719826)) sdZero1) (.node sdZero1 (.node (.leaf (-106219429122629766090)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 36024636482557053549) (.leaf 0)) (.node (.leaf (-88762605841855423105)) (.leaf (-29168860956893691355)))) (.node (.node (.leaf 0) (.leaf 23508326989533925219)) (.node (.leaf 25334845630278210822) (.leaf 0))))
            (.node (.node (.node (.leaf 34739741187265322209) (.leaf (-124296046436484674000))) sdZero1) (.node (.node (.leaf 19018447259379904467) (.leaf 0)) sdZero1)))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 47629383046305493697) (.leaf 0)) (.node (.leaf 35838542934567078396) (.leaf 0))) (.node (.node (.leaf 15494972260811190288) (.leaf 0)) (.node (.leaf (-53674994257096791949)) (.leaf (-391289363754541597377)))))
            (.node (.node (.node (.leaf 0) (.leaf (-223708132890911316341))) sdZero1) (.node (.node (.leaf (-842208168759623087)) (.leaf 203673940957128212362)) (.node (.leaf (-3757338423217581930)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 9058490648080885341) (.leaf 0)) (.node (.leaf 60598231522752711636) (.leaf (-118266197409075804688)))) (.node (.node (.leaf (-5959239077234461205)) (.leaf 3879211203586758358)) (.node (.leaf (-124072450822867073372)) (.leaf 0))))
            (.node (.node (.node (.leaf 9078677718910402153) (.leaf 74849607157240454812)) (.node (.leaf (-103815847478879730574)) (.leaf 0))) (.node (.node (.leaf 11250033751401830117) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf (-6409402499465411297)) (.leaf (-203951731075170250773)))) (.node (.node (.leaf (-4640510188966107893)) (.leaf (-5820255271780865))) (.node (.leaf 2745772944791236100) (.leaf 0))))
            (.node (.node (.node (.leaf 25544190924478542301) (.leaf (-189983165963326960071))) (.node (.leaf 37417095697936608008) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf 25192478626805629763) (.leaf 0)) sdZero1) (.node (.node (.leaf 15888380931675018105) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-20541668258929182597)) (.leaf 0)) sdZero1) sdZero2)))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 263698439298844389991) (.leaf (-444866817556460457370)))) (.node (.node (.leaf 0) (.leaf 317501580629988846859)) (.node (.leaf (-320487836968022867334)) (.leaf 0))))
            (.node (.node (.node (.leaf 27171891107126159591) (.leaf 0)) sdZero1) (.node (.node (.leaf 4453532262982508362) (.leaf 201682347326570251472)) (.node (.leaf (-48704332164198592460)) (.leaf 0)))))
          (.node
            (.node (.node sdZero1 (.node (.leaf (-30024911029034207785)) (.leaf 219675597645952946197))) (.node (.node (.leaf 5509791294375192650) (.leaf (-80879312351415474822))) sdZero1))
            (.node (.node (.node (.leaf 9701548068739832431) (.leaf (-129414868180168902227))) (.node (.leaf 14016590229385813727) (.leaf 0))) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-2730228077253551837)) (.leaf 0)) (.node (.leaf 88767611270014589836) (.leaf 0))) (.node (.node (.leaf (-33915102705786289566)) (.leaf 0)) (.node (.leaf (-87343844953171542511)) (.leaf 0))))
            (.node (.node (.node (.leaf (-27850471151988536537)) (.leaf 0)) sdZero1) (.node (.node (.leaf (-71419535677664844789)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-77793404520089094340))) (.node (.leaf 19138057545584662912) (.leaf 0))) (.node (.node (.leaf (-78664912374639872036)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 11976771527588927490) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 86464803140253824) (.leaf 0)) (.node (.leaf (-15446415315046757459)) (.leaf 62771507472034929650))) (.node (.node (.leaf 0) (.leaf 248468986390963046942)) (.node (.leaf (-86972594975484052258)) (.leaf 0))))
            (.node (.node (.node (.leaf (-43147161714057983703)) (.leaf 175681543681766801249)) sdZero1) (.node (.node (.leaf (-51623857670790368268)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 45653044268030044678)) (.node (.leaf (-21900498887812926058)) (.leaf 0))) (.node (.node (.leaf (-1601851720657181543)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 859307796776005522) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-19475148744571409405)) (.leaf 0)) (.node (.leaf 63477557411846104687) (.leaf 0))) (.node (.node (.leaf 10973324470244479488) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 2058353896421807956) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-1087048525967165476)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))))

def specDual7West_c7 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-1515500935763876359)) (.leaf 0)) sdZero1) (.node (.node (.leaf 0) (.leaf 425727617934713103510)) (.node (.leaf (-217572912031228582560)) (.leaf 0))))
            (.node (.node (.node (.leaf 20374891096304000630) (.leaf 0)) (.node (.leaf (-14292213326534456322)) (.leaf (-190315607436963241593)))) (.node (.node (.leaf 6777359798150151218) (.leaf (-316663243740941077251))) (.node (.leaf 117726876287577782236) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-6507612264354231300)) (.leaf 0)) (.node (.leaf 43916308188075852869) (.leaf 0))) (.node (.node (.leaf 45652961688055279715) (.leaf 108586461918099776794)) (.node (.leaf 63518901884477456933) (.leaf 0))))
            (.node (.node (.node (.leaf (-19948118594893843604)) (.leaf 0)) (.node (.leaf (-43065789789809143564)) (.leaf 0))) (.node (.node (.leaf (-20036910881553980090)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 23811260474618893460) (.leaf 0)) (.node (.leaf (-47604325335768960822)) (.leaf 127322357312740843452))) (.node (.node (.leaf 15403074429653811216) (.leaf 0)) (.node (.leaf 29858309336080932935) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf 149723871565760345427)) (.node (.leaf (-17960621664910771271)) (.leaf 0))) (.node (.node (.leaf (-27442045430780558285)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 49716620439702226755) (.leaf 0)) sdZero1) (.node (.node (.leaf (-19235412689309002805)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 9962088596784520112) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 3773227946510116761) (.leaf 0))) (.node (.node (.leaf (-2279721308110523237)) (.leaf 0)) (.node (.leaf (-40788346154375979185)) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf 3181613408594157829)) (.node (.leaf 35300847906690740048) (.leaf 0))) (.node (.node (.leaf 7826480398830612760) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-13372272970191074921)) (.leaf 0)) (.node (.leaf (-12346711520751148760)) (.leaf 0))) (.node (.node (.leaf (-13503217759039423708)) (.leaf 0)) sdZero1))
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 12536185192770016507) (.leaf (-201223628191204206275))) (.node (.leaf 57805856372194210206) (.leaf 0))) (.node (.node (.leaf (-24590592553250808860)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-1116951127903233756)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 15819270802628665978) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 62970805631429951) (.leaf 178920793081397345147)) sdZero1) (.node (.node (.leaf 0) (.leaf (-32836197804232430621))) (.node (.leaf 74486649123188997581) (.leaf 0))))
            (.node (.node (.node (.leaf 15492061464564584882) (.leaf 0)) (.node (.leaf (-47128235853794890419)) (.leaf 0))) (.node (.node (.leaf 38504121801059619639) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 7664840176591931722) (.leaf 0)) (.node (.leaf 65594331745959155458) (.leaf 0))) (.node (.node (.leaf 144553389918097120) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-7670891678791033738)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-27600121200206580130)) (.leaf 0)) (.node (.leaf (-69437689566301452366)) (.leaf 0))) (.node (.node (.leaf 8314386497338914268) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 21135314897194663282) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-40746294076166696299)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 33230855464351577998) (.leaf 0))) (.node (.node (.leaf 34867865020206728621) (.leaf 0)) sdZero1))
            sdZero3)
          (.node
            (.node (.node (.node (.leaf 8152879513417543927) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 4287583236970651549) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

def specDual7West_c8 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 4) (.leaf 0)) sdZero1) (.node (.node (.leaf (-83814273582031142978)) (.leaf (-244798038363566766078))) (.node (.leaf (-203830359387855502336)) (.leaf 0))))
            (.node (.node (.node (.leaf (-30039285606482771848)) (.leaf 0)) (.node (.leaf 21334504388000377496) (.leaf 260775176902333931806))) (.node (.node (.leaf 12983234169631362846) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 46433708344595193416) (.leaf 232755283290788053526)) (.node (.leaf 59981779678947767864) (.leaf 0))) (.node (.node (.leaf 22924831418853300538) (.leaf 436746943857935066594)) (.node (.leaf (-113628655263323693910)) (.leaf 0))))
            (.node (.node (.node (.leaf (-33491766680474170002)) (.leaf 160585610051139850344)) sdZero1) (.node (.node (.leaf 78635895751853453290) (.leaf 51770809445962995324)) sdZero1))))
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 37447523307286260044) (.leaf 291011654257219183262))) (.node (.node (.leaf (-35646696055720912066)) (.leaf (-251557720708605107068))) (.node (.leaf (-82821301709396066646)) (.leaf 0))))
            (.node (.node (.node (.leaf (-47278620410510010234)) (.leaf 0)) (.node (.leaf (-194146463902628048058)) (.leaf 0))) (.node (.node (.leaf (-19336956339811294794)) (.leaf 0)) (.node (.leaf (-49824073627134762180)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 15424713164455847108) (.leaf 0)) (.node (.leaf 19131871363193694016) (.leaf (-487682594810998941700)))) (.node (.node (.leaf (-7483495345368780224)) (.leaf 0)) (.node (.leaf (-290963580858957571876)) (.leaf 0))))
            (.node (.node (.node (.leaf (-22661800365910573690)) (.leaf 0)) (.node (.leaf (-141801140960710243428)) (.leaf 431672176733707119528))) (.node (.node (.leaf (-45081858937988394870)) (.leaf 172732615883052142130)) (.node (.leaf 73201004816270403254) (.leaf 0)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 13753884879227004816) (.leaf 0)) (.node (.leaf (-104148041236471644236)) (.leaf 0))) (.node (.node (.leaf 76876421740230916764) (.leaf 0)) (.node (.leaf 0) (.leaf 394639675764407050756))))
            (.node (.node (.node (.leaf 11114640540452827600) (.leaf 0)) (.node (.leaf (-7404298572747114574)) (.leaf (-345501102453706703238)))) (.node (.node (.leaf (-14888066953742268338)) (.leaf (-858774452027030422998))) (.node (.leaf 27372489139443746116) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-35377147006472758008)) (.leaf (-285304579648639335040))) (.node (.leaf (-53257619244509661744)) (.leaf 0))) (.node (.node (.leaf (-8834432933978119644)) (.leaf 0)) (.node (.leaf (-33301149792971656202)) (.leaf 244173095496539762886))))
            (.node (.node sdZero1 (.node (.leaf (-145690970637684945256)) (.leaf 212078400560229899864))) (.node (.node (.leaf 0) (.leaf 259464704602334692244)) (.node (.leaf 91149674186592296430) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 21584008444546984860) (.leaf 0)) (.node (.leaf 5883996161987780324) (.leaf 119235823062667537738))) (.node (.node (.leaf 26094183101395277586) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-14259481801879843460)) (.leaf 0)) (.node (.leaf 48710755914288496202) (.leaf 226240007739463238568))) (.node (.node (.leaf 13118919321894801098) (.leaf 577061028497065553856)) (.node (.leaf 71750019644705571300) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 255419876764025878520)) (.node (.leaf (-33021497953963131962)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-280831535794232881022))) (.node (.leaf 9043709648798501854) (.leaf 0))))
            (.node (.node (.node (.leaf 347493891318473950) (.leaf 0)) (.node (.leaf 28143146168364037972) (.leaf 0))) (.node (.node (.leaf (-10239491897626261268)) (.leaf 0)) sdZero1))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-31393974790195606272)) (.leaf 0)) (.node (.leaf (-51734645160212640872)) (.leaf 928926533793684434890))) (.node (.node (.leaf (-14488865674939650684)) (.leaf 0)) (.node (.leaf 5228156790924191086) (.leaf 250107729634182480342))))
            (.node (.node (.node (.leaf (-10619345455856874824)) (.leaf 0)) (.node (.leaf 19213436010953768982) (.leaf (-463770374501401117400)))) (.node (.node (.leaf 10339361160088232652) (.leaf 0)) (.node (.leaf 11343104589864516448) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-6740424193435714580)) (.leaf 0)) (.node (.leaf (-44788268768701251260)) (.leaf (-464773457243862517944)))) (.node (.node (.leaf (-30070845279822644300)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 8237489751542708354) (.leaf (-141123763908726128444))) sdZero1) (.node (.node (.leaf 4086350024605527946) (.leaf 240435995989635416238)) (.node (.leaf 1725059159763725378) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-34790641057035056416)) (.leaf (-294522459919861253504))) (.node (.leaf 22847195769123043682) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 221294902081292443950)) sdZero1))
            (.node (.node (.node (.leaf (-1342944858828958296)) (.leaf 0)) (.node (.leaf (-5314341502871313962)) (.leaf 0))) (.node (.node (.leaf 8018873003223009466) (.leaf 0)) (.node (.leaf 13197249308507559684) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-38756821277209867780)) (.leaf 97989997879838466310)) (.node (.leaf (-33118641419106938500)) (.leaf 0))) (.node (.node (.leaf (-11833092189106985280)) (.leaf 0)) (.node (.leaf 2819649731903687312) (.leaf 0))))
            (.node (.node (.node (.leaf 41581846759594230076) (.leaf 0)) (.node (.leaf (-5359732409195087838)) (.leaf 0))) (.node (.node (.leaf 18938071121159710166) (.leaf 0)) sdZero1)))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 6970189047425961684) (.leaf 0)) (.node (.leaf (-30945453936282355484)) (.leaf (-298901023851847514578)))) (.node (.node (.leaf (-16680676590670819100)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-28505930902828737930)) (.leaf 0)) (.node (.leaf 0) (.leaf (-343541513282939189072)))) (.node (.node (.leaf (-5922735532492210846)) (.leaf 0)) (.node (.leaf 9251781876916230034) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-38099178982951442440)) (.leaf 0)) (.node (.leaf 21654170357689453528) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf 25916960281872204170) (.leaf (-86061304511250348500))) (.node (.leaf 2261116982844954532) (.leaf 0))) (.node (.node (.leaf 4867617246790887026) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-100011495443776796228))) (.node (.leaf (-18471250088166177158)) (.leaf 0))) (.node sdZero1 (.node (.leaf (-24760716613481764720)) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf (-214485296695264689060))) (.node (.leaf (-27122795751509213448)) (.leaf 0))) (.node (.node (.leaf 4426876273171742230) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-12005975877797743992)) (.leaf (-18736758069318259008))) (.node (.leaf (-20308731834269964584)) (.leaf 0))) (.node (.node (.leaf 13942436624255672048) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-10054936643778728682)) (.leaf 0)) sdZero1) sdZero2))))))

def specDual7West_c9 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 23052080503602170232) (.leaf 0)) (.node (.leaf 33233229223008320858) (.leaf (-450586593266227865070)))) (.node (.node (.leaf 0) (.leaf 531772223102064063435)) sdZero1))
            (.node (.node (.node (.leaf (-41322587612097320604)) (.leaf 535808958607188288853)) sdZero1) (.node (.node (.leaf (-1220628647190417254)) (.leaf 0)) (.node (.leaf 14789103920735899718) (.leaf (-551122287800543064592))))))
          (.node
            (.node (.node (.node (.leaf (-27848242672179652206)) (.leaf (-207018480885882857142))) (.node (.leaf (-12238290806178399254)) (.leaf 0))) (.node (.node (.leaf (-35182998050987279006)) (.leaf (-162396631986829768478))) (.node (.leaf (-32332272524652318992)) (.leaf 0))))
            (.node (.node (.node (.leaf (-9185716300550854052)) (.leaf 225091284400438074452)) (.node (.leaf (-15165469286693208392)) (.leaf 0))) (.node (.node (.leaf (-14814228104745010086)) (.leaf 0)) (.node (.leaf 8184573308051973232) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-30409645941431271432)) (.leaf 439766081768999763150)) (.node (.leaf (-1574808789923265224)) (.leaf 0))) (.node (.node (.leaf (-9733149683975040988)) (.leaf 0)) (.node (.leaf 977255913465058450) (.leaf 197752006159094487058))))
            (.node (.node (.node (.leaf 0) (.leaf 144428573682189106146)) sdZero1) (.node (.node (.leaf 2191544446113393834) (.leaf (-388427661070522963932))) (.node (.leaf 16508353167687399982) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-5314624923166308972)) (.leaf 160869166979950527442)) (.node (.leaf (-443953076982920398)) (.leaf 0))) (.node (.node (.leaf (-15818147326330997418)) (.leaf 218235504868744901704)) (.node (.leaf 16241068162428883570) (.leaf 0))))
            (.node (.node sdZero1 (.node (.leaf 20405588575895752934) (.leaf 0))) (.node (.node (.leaf (-9608385538840100976)) (.leaf 0)) sdZero1)))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 58209488071089521914) (.leaf 0)) (.node (.leaf 38833819955796198270) (.leaf 278641072644821115212))) (.node (.node (.leaf 9272200788048466634) (.leaf 0)) (.node (.leaf 52041873444710367500) (.leaf (-79946386523962917678)))))
            (.node (.node (.node (.leaf (-16746000164486989988)) (.leaf 0)) (.node (.leaf 4210422734393167808) (.leaf 64887435912014642668))) (.node (.node (.leaf 0) (.leaf (-108083632427714622080))) (.node (.leaf 4236034395117390478) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 12532885282772580530) (.leaf 0)) (.node (.leaf 18175832788533395650) (.leaf 0))) (.node (.node (.leaf (-6048531433771152178)) (.leaf 240361462011562789600)) (.node (.leaf 30107605905559973480) (.leaf 0))))
            (.node (.node (.node (.leaf 33185996953495579984) (.leaf 28689511043800813288)) (.node (.leaf 22751994229333019272) (.leaf 0))) (.node (.node (.leaf (-21837763799853741476)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-17771929776833723522)) (.leaf (-161517323785332288986))) (.node (.leaf (-30149344743828035562)) (.leaf 0))) (.node (.node (.leaf (-1798003124455570634)) (.leaf (-404420527814122263372))) (.node (.leaf 42084748072321808604) (.leaf 0))))
            (.node (.node (.node (.leaf 14049648875225709706) (.leaf (-189247802607162254602))) (.node (.leaf (-8886570570624658914)) (.leaf 0))) (.node (.node (.leaf (-6865845656575226862)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 25918222994925845976) (.leaf (-207308867284050289508))) (.node (.leaf (-16776337602269886682)) (.leaf 0))) (.node (.node (.leaf (-13267358442719398730)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 3678620003530921590) (.leaf 0)) sdZero1) sdZero2)))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf (-62523411847404040956)) (.leaf 0))) (.node (.node (.leaf 10083565831598018272) (.leaf (-79392054465425462694))) (.node (.leaf 79154807407460741466) (.leaf 0))))
            (.node (.node (.node (.leaf (-169253235986745406)) (.leaf 0)) (.node (.leaf 59670566743318105706) (.leaf (-56292391050492232108)))) (.node (.node (.leaf (-9011052613950087432)) (.leaf 586515939946322459856)) (.node (.leaf (-7823424360796384894)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 12964637603552202568) (.leaf 0)) (.node (.leaf (-15233909972117612426)) (.leaf 193327989649641348456))) (.node (.node (.leaf (-23086730826917706934)) (.leaf (-161750828367977345148))) (.node (.leaf (-15920107866720762618)) (.leaf 0))))
            (.node (.node (.node (.leaf (-1176157975252168576)) (.leaf 0)) (.node (.leaf (-3798398475882966326)) (.leaf 0))) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 5669088406587975950) (.leaf 422680488099827142092)) (.node (.leaf (-3579890460855356092)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-100870385841811470440))) (.node (.leaf (-4677210456581660986)) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf (-355107478615354796400))) (.node (.leaf 27853203700005129352) (.leaf 0))) (.node (.node (.leaf 25413809414711162792) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 22529434179164814692) (.leaf 0)) (.node (.leaf 13341908513627336734) (.leaf 0))) (.node (.node (.leaf 7556464058739207884) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 20324053658652852242) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 23128070387101686702) (.leaf (-383824380333804788300))) (.node (.leaf (-57733963728417627882)) (.leaf 0))) (.node (.node (.leaf (-504973820657403036)) (.leaf 0)) (.node (.leaf (-70756481910647316786)) (.leaf 0))))
            (.node (.node (.node (.leaf (-15814101730307973982)) (.leaf 45943814765630707990)) sdZero1) (.node (.node (.leaf (-4338831551102967648)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node sdZero1 (.node (.leaf 6336544647321994148) (.leaf 0))) (.node (.node (.leaf 22737013952471963328) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-8633782313562275868)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 44948369674625513388) (.leaf (-75352339789090704176))) (.node (.leaf (-18304594634463270748)) (.leaf 0))) (.node (.node (.leaf 8105802656102978866) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-18614282326760632422)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 11694748419537984524) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))))

def specDual7West_c10 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 11264835863520066582) (.leaf 0)) (.node (.leaf 167468761832070352438) (.leaf 0))) (.node (.node (.leaf (-47837474738491212352)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 43202969480315472870) (.leaf (-77790725836728377642))) sdZero1) (.node (.node (.leaf 43616216770295565458) (.leaf (-79334976732647813700))) (.node (.leaf 13963897348480145614) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-55708175622285385254)) (.leaf 0)) (.node (.leaf (-82628727243753909736)) (.leaf (-111377517144564667148)))) (.node (.node (.leaf (-23752260925737822482)) (.leaf 0)) (.node (.leaf 54622521930585941066) (.leaf 305484825804608424294))))
            (.node (.node (.node (.leaf 41249425622959874264) (.leaf 0)) (.node (.leaf (-12055953574382378338)) (.leaf 0))) (.node (.node (.leaf (-16717563859383615586)) (.leaf (-39784939621912330314))) (.node (.leaf (-6333771880711015576)) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-174437536939562180490))) (.node (.leaf (-40286678170703839432)) (.leaf 0))) (.node sdZero1 (.node (.leaf 79166798602954667750) (.leaf (-132605943003874718054)))))
            (.node (.node sdZero1 (.node (.leaf (-16377123672766613668)) (.leaf (-257734264048547802220)))) (.node (.node (.leaf 17699708194263677486) (.leaf 231737778889553982130)) (.node (.leaf 29267529027651829980) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 12529003743553298284) (.leaf 0)) (.node (.leaf 18771467086134011734) (.leaf 0))) (.node (.node (.leaf (-37642955554670335338)) (.leaf 0)) (.node (.leaf 52987096107956183830) (.leaf 0))))
            (.node (.node (.node (.leaf 12943181309049237056) (.leaf (-326783069348185570806))) (.node (.leaf 54402408195001885862) (.leaf 0))) (.node (.node (.leaf 18564492054438110880) (.leaf 0)) sdZero1)))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-7111169450554068256)) (.leaf 0)) (.node (.leaf (-48359472803217627778)) (.leaf 0))) (.node (.node (.leaf 4442167535898674382) (.leaf 363777973550127827154)) (.node (.leaf 24235396581799108844) (.leaf 0))))
            (.node (.node sdZero1 (.node (.leaf (-2672819600540252)) (.leaf 0))) (.node (.node (.leaf 7660960847501950034) (.leaf (-38101141949979546870))) (.node (.leaf (-17119913142118724506)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-10160920439410112510)) (.leaf 82560888806775772276)) (.node (.leaf (-24151805549073734506)) (.leaf 0))) (.node (.node (.leaf (-3243078863678809326)) (.leaf 0)) (.node (.leaf 28600283533536193068) (.leaf 0))))
            (.node (.node (.node (.leaf (-12335389403059107626)) (.leaf 146357732527231281542)) (.node (.leaf (-15706768544553910874)) (.leaf 0))) (.node (.node (.leaf 13726957059930776622) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-18740035999339692110)) (.leaf 0)) (.node (.leaf 31835410009375123672) (.leaf (-125066742394687089802)))) (.node (.node (.leaf 0) (.leaf 108421833549999014704)) (.node (.leaf (-18285248157995045166)) (.leaf 0))))
            (.node (.node (.node (.leaf (-14779845330390667924)) (.leaf 0)) sdZero1) (.node (.node (.leaf 8126887119553150662) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 70963097616403394218)) (.node (.leaf (-39626387674366986438)) (.leaf 0))) (.node (.node (.leaf (-16125882553973326684)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 5533728950370754724) (.leaf 0)) sdZero1) sdZero2)))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 11254494824788796916) (.leaf 0)) (.node (.leaf (-113198268562037890128)) (.leaf 880215967243488748628))) (.node (.node (.leaf 11390852567376826286) (.leaf 0)) (.node (.leaf (-32121327799148290206)) (.leaf (-109305475034426875906)))))
            (.node (.node (.node (.leaf 0) (.leaf (-423517024874290413278))) (.node (.leaf (-18205021537653115406)) (.leaf 0))) (.node (.node (.leaf 29703392388940748378) (.leaf 119629157379846898206)) (.node (.leaf (-11783962699178037690)) (.leaf 0)))))
          (.node
            (.node (.node sdZero1 (.node (.leaf (-48523937226857477328)) (.leaf (-92805398838983519846)))) (.node (.node (.leaf 25516570526976935308) (.leaf 23474704188008366636)) (.node (.leaf (-58027991693896615564)) (.leaf 0))))
            (.node (.node (.node (.leaf (-3011843113724199936)) (.leaf 0)) (.node (.leaf (-65426737549580127680)) (.leaf 0))) (.node (.node (.leaf (-12754192647205992888)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 24410251522271808102) (.leaf 0)) (.node (.leaf 0) (.leaf (-413592433144943818868)))) (.node (.node (.leaf 41955147921040543310) (.leaf 0)) (.node (.leaf (-23074361196431801910)) (.leaf 0))))
            (.node (.node (.node (.leaf 8503437175014225586) (.leaf (-211030571156146827638))) sdZero1) (.node (.node (.leaf 27043106049023199096) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 18869922703174936630) (.leaf (-60555039810410136398))) (.node (.leaf (-18545964241886312088)) (.leaf 0))) (.node (.node (.leaf (-38455901608426204)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-10569247570192016080)) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-37611880302043454318)) (.leaf 251536852383441219404)) (.node (.leaf (-67710585011280028264)) (.leaf 0))) (.node (.node (.leaf 32170321024658094646) (.leaf 103372918632317073382)) (.node (.leaf 34400099584270185784) (.leaf 0))))
            (.node (.node (.node (.leaf 21535422162895156654) (.leaf 0)) (.node (.leaf 31501130106764750410) (.leaf 0))) (.node (.node (.leaf 8033600577185094414) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node sdZero1 (.node (.leaf (-27358041996300735244)) (.leaf 0))) (.node (.node (.leaf 46923952366585413342) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 24733557952898470354) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 12043314761397951436) (.leaf 0)) (.node (.leaf 20803340896121775478) (.leaf 0))) (.node (.node (.leaf 16737698143184982556) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-18372795533190954470)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 21419624501748941698) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))))

def specDual7West_c11 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 243949447534813706062) (.leaf 0))) (.node sdZero1 (.node (.leaf 147326246193274815678) (.leaf (-580486986429543425475)))))
            (.node (.node (.node (.leaf (-5626336684431472864)) (.leaf 30396553738567302423)) (.node (.leaf 6949948776390330052) (.leaf 0))) (.node (.node (.leaf 45581756448544539100) (.leaf 0)) (.node (.leaf (-12717156802427703828)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-8021093832930738790)) (.leaf 0)) (.node (.leaf (-30767959613201164598)) (.leaf (-490140399961338506686)))) (.node (.node (.leaf 2981715766365207812) (.leaf 0)) (.node (.leaf 9718842658556834116) (.leaf 0))))
            (.node (.node (.node (.leaf (-64507239985154533976)) (.leaf 228622315740592132378)) (.node (.leaf (-46731420712142069466)) (.leaf 0))) (.node (.node (.leaf (-27033373359134986160)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 15609054335708435848) (.leaf (-277142043114100888540))) sdZero1) (.node (.node (.leaf 10508665323080531888) (.leaf (-223245825255612744538))) (.node (.leaf 3867270899002196868) (.leaf 0))))
            (.node (.node (.node (.leaf 4972832795264538718) (.leaf 0)) (.node (.leaf 41835092829968981954) (.leaf 0))) (.node (.node (.leaf 35406167421567621164) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 38811490928488136676) (.leaf (-177369734170259944730))) (.node (.leaf 12131348012067756050) (.leaf 0))) (.node (.node (.leaf (-7696686980847437862)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 25760560451467944762) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 57676677204301319372) (.leaf 0)) (.node (.leaf 4062866834746322460) (.leaf (-972362581908969631424)))) (.node (.node (.leaf 56201039463608227134) (.leaf (-57378781607066370350))) (.node (.leaf (-32322875415664314544)) (.leaf 0))))
            (.node (.node sdZero1 (.node (.leaf (-30315789068647909494)) (.leaf 0))) (.node (.node (.leaf 11295993829279333288) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node sdZero1 (.node (.leaf 11330268412562056566) (.leaf 0))) (.node (.node (.leaf 10734713490708892688) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 4967151823196086116) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 38267946689198829448) (.leaf 0)) (.node (.leaf (-12040679075736324412)) (.leaf 0))) (.node (.node (.leaf 5514511400345819768) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 614060539603341476) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 56092802345759267582) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-50972405066968088386)) (.leaf 0)) sdZero1) (.node (.node (.leaf (-34333427399578186826)) (.leaf (-201911167576100505774))) (.node (.leaf 33278036766107355602) (.leaf 0))))
            (.node (.node (.node (.leaf 32547236321402937402) (.leaf (-58499861698671700574))) (.node (.leaf (-25112643265574069934)) (.leaf 0))) (.node (.node (.leaf (-5412962400912920148)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 11536714492303743882) (.leaf 233326104969440690480)) (.node (.leaf 49334524686166609208) (.leaf 0))) (.node (.node (.leaf (-21806565022773438626)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 16530870288608909330) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-24877619954868104140)) (.leaf 0)) (.node (.leaf (-2654464864329578160)) (.leaf 0))) (.node (.node (.leaf (-17360056976278287114)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 32431994282294127264) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-50370157065254711614)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-41285075163466649738)) (.leaf (-390241553650449478850))) (.node (.leaf 8213464850750842764) (.leaf 0))) (.node (.node (.leaf (-57074184887784103330)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 1756643217578677508) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 19638192243497992884) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-14156811008362977824)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

def specDual7West_c12 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 62887970072488150474) (.leaf (-412131585353478041904)))) (.node sdZero1 (.node (.leaf 249125798042932019496) (.leaf (-303156417071793182961)))))
            (.node (.node (.node (.leaf 208736193665773622136) (.leaf 103763160268096587845)) (.node (.leaf (-102878479004738566526)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-155767568202167617228))) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 17430198217444928808) (.leaf 0)) (.node (.leaf 219075312835270670988) (.leaf 213354122424029134724))) (.node (.node (.leaf (-15534044017014804300)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 35700425181508375380) (.leaf 5543707260820071924)) sdZero1) (.node (.node (.leaf 121076438371616352428) (.leaf 0)) (.node (.leaf (-73422380796228887160)) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 586823374907147649986)) (.node (.leaf 98861839532165895054) (.leaf 0))) (.node (.node (.leaf (-50299971960625133444)) (.leaf 0)) (.node (.leaf (-161084806948286386420)) (.leaf 294264535364438212888))))
            (.node (.node (.node (.leaf 9734465107277156118) (.leaf 0)) (.node (.leaf (-97859024191544111232)) (.leaf 206279445297302068440))) (.node (.node (.leaf (-27129211413338481754)) (.leaf 114306814828495926462)) (.node (.leaf (-185384214423633371888)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-3594682049231243798)) (.leaf 608587050238580914718)) sdZero1) (.node sdZero1 (.node (.leaf 116361327251443649902) (.leaf 0))))
            (.node (.node (.node (.leaf 23744565073716404386) (.leaf (-533061877987312273778))) (.node (.leaf 264915948003869596496) (.leaf 0))) (.node (.node (.leaf (-16380120547908923620)) (.leaf 0)) sdZero1)))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 60350377813913283806) (.leaf 253253792268882836718)) (.node (.leaf 51373970836118632670) (.leaf 0))) (.node (.node (.leaf 2288377809062365504) (.leaf 14784605675673421372)) (.node (.leaf (-27026247916473636690)) (.leaf 0))))
            (.node (.node (.node (.leaf 23632389030500544254) (.leaf 359990104115598127674)) (.node (.leaf (-28874776988944412746)) (.leaf 0))) (.node (.node (.leaf (-4171480018387304970)) (.leaf (-43976439936004254912))) (.node (.leaf 43772491256826814988) (.leaf 0)))))
          (.node
            (.node (.node sdZero1 (.node (.leaf 33154307759981153684) (.leaf 236443519072622401230))) (.node (.node (.leaf 0) (.leaf 43889686014397928430)) (.node (.leaf (-66533552403222880126)) (.leaf 0))))
            (.node (.node (.node (.leaf (-18851594289791687498)) (.leaf 125013206878858638852)) (.node (.leaf (-88781001992061363676)) (.leaf 0))) (.node (.node (.leaf 31494953969622215244) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 10910941291896008210) (.leaf 0)) (.node (.leaf 0) (.leaf 435795806396613531336))) (.node (.node (.leaf (-10431260028421216898)) (.leaf (-153987757916928738486))) (.node (.leaf (-13365226826950944324)) (.leaf 0))))
            (.node (.node (.node (.leaf (-46397813322469517570)) (.leaf (-127064067794697801838))) (.node (.leaf 61440841063884700352) (.leaf 0))) (.node (.node (.leaf 55027017313320500692) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-81631328277184576750)) (.leaf 0)) (.node (.leaf 13651686954993849672) (.leaf 0))) (.node (.node (.leaf (-43092340730023394842)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-33388505501731875398)) (.leaf 0)) sdZero1) sdZero2)))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-125997091444608052546))) (.node (.leaf 36473569467071813358) (.leaf 0))) (.node (.node (.leaf 27914319970196821658) (.leaf 0)) (.node (.leaf (-46880549262184606936)) (.leaf 0))))
            (.node (.node sdZero1 (.node (.leaf 7317821612577907758) (.leaf 82831009130135528380))) (.node (.node (.leaf 8352923845717770920) (.leaf 0)) (.node (.leaf (-14711514174667609524)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-20261078809923274250)) (.leaf (-209943882436968577260))) (.node (.leaf 4489169782380732402) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 107809708010492496536)) (.node (.leaf (-16606638587526327316)) (.leaf 0))))
            (.node (.node sdZero1 (.node (.leaf (-19956991610336143038)) (.leaf 0))) (.node (.node (.leaf (-8664236676077364286)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-27821810108798114304)) (.leaf 0)) (.node (.leaf 0) (.leaf (-435884173468924593364)))) (.node (.node (.leaf (-3412152161728111654)) (.leaf 0)) (.node (.leaf (-43184273022308534672)) (.leaf 0))))
            (.node (.node (.node (.leaf (-24472231730770500208)) (.leaf (-180004923577430935240))) (.node (.leaf 12313417006592417000) (.leaf 0))) (.node (.node (.leaf 7895620598737423030) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-15912599245013130068)) (.leaf 0)) (.node (.leaf 8189891478114944156) (.leaf 0))) (.node (.node (.leaf (-13497479823509306822)) (.leaf 0)) sdZero1))
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 80648195308887455016) (.leaf 0)) (.node (.leaf 31891438113986197332) (.leaf (-1070825153273291810244)))) (.node (.node (.leaf 19509237119997934612) (.leaf 5006227330961380776)) (.node (.leaf 7202218903662956404) (.leaf 0))))
            (.node (.node sdZero1 (.node (.leaf 600250714578420304) (.leaf 0))) (.node (.node (.leaf (-10974562980120487256)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 2039982065488524146) (.leaf 171251751719388350892)) sdZero1) (.node (.node (.leaf (-1382369401584809944)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-44482121071320377640)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 24053903282444558672) (.leaf (-484269535451358387876))) (.node (.leaf (-8444430060769920248)) (.leaf 0))) (.node (.node (.leaf 18574228994830455646) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 46149964573908237588) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 40716336838336986780) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))))

def specDual7West_c13 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-90811857116235805734)) (.leaf (-1197463422354496701782))) (.node (.leaf 13570650609504662144) (.leaf 0))) (.node sdZero1 (.node (.leaf (-2424031138555555544)) (.leaf (-384837669830317867524)))))
            (.node (.node (.node (.leaf (-21195937933457843676)) (.leaf 0)) (.node (.leaf (-79457230928914299220)) (.leaf 111301392246356810568))) (.node (.node (.leaf 23812757420307518280) (.leaf 0)) (.node (.leaf 8298219411872815980) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-206874782872924029908))) (.node (.leaf (-43289589927579069408)) (.leaf 0))) (.node (.node (.leaf 10998658109518220596) (.leaf 53996363520447988224)) (.node (.leaf (-21470813415255222564)) (.leaf 0))))
            (.node (.node (.node (.leaf (-12942009991703688560)) (.leaf 0)) (.node (.leaf 90163933024549864762) (.leaf 0))) (.node (.node (.leaf (-22949510213515680094)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 18937938071220542954) (.leaf 0)) (.node (.leaf (-29085771617198832534)) (.leaf 0))) (.node (.node (.leaf (-9550620576494920702)) (.leaf 0)) (.node (.leaf (-2303184518473901676)) (.leaf 0))))
            (.node (.node (.node (.leaf (-13278713845733968044)) (.leaf (-131643252377831445648))) sdZero1) (.node (.node (.leaf (-6513223252757276300)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 41100161063303785944) (.leaf 0)) (.node (.leaf (-11726588672806059632)) (.leaf 0))) (.node (.node (.leaf 6283529081223208448) (.leaf 0)) sdZero1))
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-72582423921823047540)) (.leaf 346399873691282581260)) (.node (.leaf 86214839223292018766) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 289720581583473301740)) (.node (.leaf 22520394834439698688) (.leaf 0))))
            (.node (.node (.node (.leaf (-6460468831625435434)) (.leaf (-435472738404407186500))) (.node (.leaf 42042185809792657346) (.leaf 0))) (.node (.node (.leaf 4949296147396496350) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-24389338717949591786)) (.leaf (-153911926788212186488))) (.node (.leaf 38679887508842268510) (.leaf 0))) (.node (.node (.leaf 3523165336745013022) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-14656708645717560648)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-31902830823113611204)) (.leaf 284305625537608446064)) (.node (.leaf 22904341965116653406) (.leaf 0))) (.node (.node (.leaf 4154729442228368480) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-21398072031461163118)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 9274140433605302790) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-213046253612387338)) (.leaf 0)) (.node (.leaf (-249675558896776646112)) (.leaf (-633503888948007307582)))) (.node (.node (.leaf 23153240750515938034) (.leaf 239333664814990844040)) (.node (.leaf 32959355696520471872) (.leaf 0))))
            (.node (.node (.node (.leaf (-10068793181169433596)) (.leaf 5086475513089251492)) (.node (.leaf (-16779180510807019744)) (.leaf 0))) (.node (.node (.leaf (-3510229025779586440)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-55336006314732479800)) (.leaf 0)) (.node (.leaf 19256412000035595348) (.leaf 0))) (.node (.node (.leaf (-22253289753023098)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-12237087199946743742)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-15478434516650838426)) (.leaf 0)) (.node (.leaf (-3727970568282629308)) (.leaf 0))) (.node (.node (.leaf (-709411669487473304)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-13257032401461524698)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 4578163790521054108) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 57974440080735821756) (.leaf 1067867105854618601224)) (.node (.leaf (-72051584178901632096)) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-4237620828828485048)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-52243226215825313136)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        sdZero5)))

def specDual7West_c14 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-11264835863520066578)) (.leaf 236819987544251174532)) (.node (.leaf (-272674443523924449228)) (.leaf 0))) (.node (.node (.leaf (-35472519058756508926)) (.leaf 0)) (.node (.leaf 210498859020537848820) (.leaf (-201390514242360067573)))))
            (.node (.node (.node (.leaf 90788927670698793282) (.leaf 38846919650108782023)) (.node (.leaf (-132871062992248582522)) (.leaf 0))) (.node (.node (.leaf (-14526220593031657300)) (.leaf 0)) (.node (.leaf (-38889453038488726546)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 1322711010169590436) (.leaf 0)) (.node (.leaf 22831202560192856242) (.leaf 332508194634118147468))) (.node (.node (.leaf (-14275857778928788440)) (.leaf (-395192421580724540098))) (.node (.leaf 40941748556335706292) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf (-527588332907983688022))) sdZero1) (.node (.node (.leaf 27538686578666309104) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-11387517926578183550)) (.leaf 0)) (.node (.leaf 14102393853133314320) (.leaf 314866271729477633124))) (.node (.node (.leaf (-21288815714739415284)) (.leaf 161335744663581160962)) (.node (.leaf 35424392077463302500) (.leaf 0))))
            (.node (.node (.node (.leaf 27827245836464116170) (.leaf 149828541336780344122)) (.node (.leaf 2062564272724854340) (.leaf 0))) (.node (.node (.leaf 2077095993944988992) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-785790818627038870)) (.leaf 0)) (.node (.leaf (-33649580600801220198)) (.leaf 0))) (.node (.node (.leaf (-4947188720337753320)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 42328565735717903676) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-47410452226120748646)) (.leaf 0)) (.node (.leaf (-77334458685368253254)) (.leaf (-205723062708565566876)))) (.node (.node (.leaf (-20664521849345870740)) (.leaf 0)) (.node (.leaf 32393701284632400192) (.leaf 0))))
            (.node (.node (.node (.leaf (-6617031587956361230)) (.leaf 58841002385009283268)) (.node (.leaf (-13685663212483088732)) (.leaf 0))) (.node (.node (.leaf (-560164034003168668)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-70485530486572980582)) (.leaf (-282072740018771223428))) (.node (.leaf 24315611496008005888) (.leaf 0))) (.node (.node (.leaf (-17818639345921396052)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-44762529648859889304)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-57470425613398225142)) (.leaf 0)) (.node (.leaf (-3974924573435597330)) (.leaf 0))) (.node (.node (.leaf (-9373720102513079174)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-40828226894973575666)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-21966645413660371676)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 51925115781221022000) (.leaf 0)) sdZero1) (.node (.node (.leaf 6232773524579040392) (.leaf 241954354891765456384)) (.node (.leaf 28223059449101449856) (.leaf 0))))
            (.node (.node (.node (.leaf (-28731832352657660670)) (.leaf 0)) (.node (.leaf 4744972605662067976) (.leaf 0))) (.node (.node (.leaf 26275201635445910596) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 9578551395378424256)) (.node (.leaf 28961609486872395344) (.leaf 0))) (.node (.node (.leaf (-13294739823877714698)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-693782718167109522)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-24993315156354386920)) (.leaf 317263476244290884728)) (.node (.leaf (-24475849856994731144)) (.leaf 0))) (.node (.node (.leaf (-12985034412973352136)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 2986486178048795708) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-4497001339440138546)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-9845352139220976130)) (.leaf (-326860090845892063544))) (.node (.leaf 61408294570276374816) (.leaf 0))) (.node (.node (.leaf (-8548842537928908290)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 4788096997512445984) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 23756588759011729638) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 17524966782693842370) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

def specDual7West_c15 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-49301877782547887442)) (.leaf 0)) (.node (.leaf (-54116059844345738664)) (.leaf (-387269471714619001160)))) (.node (.node (.leaf (-41177653925661135424)) (.leaf (-74211728015158562632))) (.node (.leaf 20710437017324765956) (.leaf 0))))
            (.node (.node (.node (.leaf 6544188078399101950) (.leaf (-167583199370414996608))) (.node (.leaf (-9175525267482621476)) (.leaf 0))) (.node (.node (.leaf (-54469363302439460148)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 20160995720601593566) (.leaf (-172469400316697308764))) (.node (.leaf 31710669082824800800) (.leaf 0))) (.node (.node (.leaf (-10466986466269897106)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-12151255015052013326)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-20771319841695197986)) (.leaf 0)) (.node (.leaf 38243772655267057728) (.leaf 0))) (.node (.node (.leaf (-5123222762065299078)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-407844263555069772)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-17346861282320010526)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 701959047105198598) (.leaf (-311885249051009849756))) (.node (.leaf (-83921071202476084044)) (.leaf 0))) (.node (.node (.leaf (-7057641638653127108)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-10263825070070743264)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 33646982417158466844) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-10645333580397647558)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-28075851302639898256)) (.leaf 0)) (.node (.leaf 117026429940466696988) (.leaf 0))) (.node (.node (.leaf (-77275240578999515112)) (.leaf 0)) sdZero1))
            sdZero3)
          (.node
            (.node (.node (.node (.leaf (-2975480890004769512)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-10716866675514301480)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-1340450160348427188)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)))

def specDual7West_c16 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 162412859170393489684) (.leaf (-955830401122120374050)))) (.node (.node (.leaf 70236941376243536218) (.leaf 0)) (.node (.leaf (-359324822267916566698)) (.leaf 0))))
            (.node (.node sdZero1 (.node (.leaf (-23485048661687666906)) (.leaf 288299858157591816188))) (.node (.node (.leaf 8132245727574113070) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-69065656210888379088)) (.leaf 19062485707977992458)) sdZero1) (.node (.node (.leaf 115464485529170316260) (.leaf 436499888806574434324)) (.node (.leaf (-142764413759769080508)) (.leaf 0))))
            (.node (.node (.node (.leaf (-28200803468670490740)) (.leaf 0)) (.node (.leaf 341942702503247239430) (.leaf 0))) (.node sdZero1 (.node (.leaf 44789391935873271062) (.leaf (-462771513851072588354)))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-90725408364507924520)) (.leaf 0)) (.node (.leaf (-3937843275764717540)) (.leaf (-84984785961798096948)))) (.node (.node (.leaf 26688063000742399392) (.leaf 319862870720446124032)) sdZero1))
            (.node (.node sdZero1 (.node (.leaf 153361974204919631804) (.leaf (-240178542516539128260)))) (.node (.node (.leaf (-30904495549220596032)) (.leaf 196903561912285576944)) (.node (.leaf 119172299998929293768) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-46742046546218221132)) (.leaf 0)) (.node (.leaf 33383874003690050960) (.leaf 0))) (.node (.node (.leaf 41590084504269214976) (.leaf 57112802411905151412)) (.node (.leaf 10516925031772571384) (.leaf 0))))
            (.node (.node (.node (.leaf (-28629059713918262092)) (.leaf 0)) (.node (.leaf (-155892750132008228032)) (.leaf 55584669807207234728))) (.node (.node (.leaf (-121203790314373551504)) (.leaf 0)) (.node (.leaf 133486200157676539560) (.leaf 0)))))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 91188372767637996764) (.leaf 483634548393407054016)) (.node (.leaf 129720401343152996840) (.leaf 0))) (.node sdZero1 (.node (.leaf 0) (.leaf (-361453064372472420700)))))
            (.node (.node (.node (.leaf (-30144946665704882556)) (.leaf 0)) (.node (.leaf 0) (.leaf (-17123573481664247640)))) (.node (.node (.leaf (-32887379277448821688)) (.leaf 0)) (.node (.leaf (-56392538157958317856)) (.leaf 260218931479128444936)))))
          (.node
            (.node (.node (.node (.leaf 51149124543521933364) (.leaf 182908318394927414572)) (.node (.leaf 80321543366658854024) (.leaf 0))) (.node (.node (.leaf (-134569879381661500132)) (.leaf (-246787173082101089788))) (.node (.leaf (-1414966291985142912)) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf (-238028726128351692844))) (.node (.leaf 25349051717891202184) (.leaf 0))) (.node (.node (.leaf (-12889826669805684416)) (.leaf 0)) (.node (.leaf (-187256556113249285952)) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-31750054492243623556)) (.leaf 0)) (.node (.leaf 24732591289206197292) (.leaf (-740040208339492740584)))) (.node (.node (.leaf (-32417377166456830048)) (.leaf (-151139287739798847104))) (.node (.leaf 4943834122161410120) (.leaf 0))))
            (.node (.node (.node (.leaf (-53731822265572421932)) (.leaf 0)) (.node (.leaf 78415085845183548964) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 441535418986664272264)) sdZero1)))
          (.node
            (.node (.node sdZero1 (.node (.leaf (-39799123773986156816)) (.leaf 277914589307432329232))) (.node sdZero1 (.node (.leaf 132520101525291728680) (.leaf 0))))
            (.node (.node (.node (.leaf 35780249412472466040) (.leaf 43394331331149291568)) (.node (.leaf (-78698142753492750936)) (.leaf 0))) (.node (.node (.leaf 141497900607716963256) (.leaf 0)) sdZero1))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-75951974764161510868)) (.leaf 0)) (.node (.leaf 248094653571385945532) (.leaf (-257060528956402561312)))) (.node (.node (.leaf (-34153979208519137604)) (.leaf 247347710865144852628)) (.node (.leaf (-230526652056368579296)) (.leaf 0))))
            (.node (.node (.node (.leaf (-51664255717171554820)) (.leaf 22310400256120420460)) (.node (.leaf 39311070842088167900) (.leaf 0))) (.node (.node (.leaf 90756633321431866236) (.leaf 319661576026007396356)) (.node (.leaf (-89047685440361142848)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 67388815174947877476) (.leaf 0)) sdZero1) (.node (.node (.leaf 12405844220225716908) (.leaf 0)) (.node (.leaf 33176783245989924168) (.leaf 0))))
            (.node (.node (.node (.leaf 49574811525151526848) (.leaf 0)) (.node (.leaf 45024482767329294968) (.leaf 222496410154380224184))) (.node (.node (.leaf (-897813740862828432)) (.leaf (-5949350619690577392))) (.node (.leaf (-51418871406760588920)) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-34548157750594727060)) (.leaf (-12380925755937457592))) (.node (.leaf 140331098932065649136) (.leaf 0))) (.node (.node (.leaf (-70832047354596141020)) (.leaf 0)) (.node (.leaf (-88001322074928111872)) (.leaf (-11972226025225582332)))))
            (.node (.node (.node (.leaf 31443582537376667936) (.leaf 0)) (.node (.leaf (-76967373192033610944)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 26872853281795734860)) (.node (.leaf (-174984729214196025296)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-14702075558933621156)) (.leaf (-392692965992843870148))) (.node (.leaf 16251866953457326572) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-344834394284544606192))) (.node (.leaf (-72550518886171646736)) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf 147538625995525883836)) (.node (.leaf 41933504376232482956) (.leaf 0))) (.node (.node (.leaf (-191584578005278970580)) (.leaf 0)) sdZero1)))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-90791809212495123804)) (.leaf 0)) (.node (.leaf (-34316365324864373560)) (.leaf (-62027667058887316380)))) (.node (.node (.leaf 29153996413042273972) (.leaf 3329420268391145816)) sdZero1))
            (.node (.node sdZero1 (.node (.leaf 96168858900613571848) (.leaf (-195712020490762218092)))) (.node sdZero1 (.node (.leaf (-36345641724929067136)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-157738681150602214052)) (.leaf 0)) (.node (.leaf (-45051856000705136996)) (.leaf 36837070499675728428))) (.node (.node (.leaf (-159832504357655317196)) (.leaf 0)) (.node (.leaf 38084540098015328704) (.leaf 0))))
            (.node (.node (.node (.leaf (-1684648317823289844)) (.leaf (-416988805341040545532))) (.node (.leaf 57345214676293529492) (.leaf 0))) (.node (.node (.leaf 8003645008348648932) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 79264929270768395432) (.leaf (-432786350550832763064))) (.node (.leaf (-54614637962757046596)) (.leaf 0))) (.node (.node (.leaf 72371466871873620632) (.leaf (-70389342219745839128))) (.node (.leaf 62737426929765268664) (.leaf 0))))
            (.node (.node (.node (.leaf (-111772538535138885380)) (.leaf 243851405930553209672)) (.node (.leaf 29338680921743144348) (.leaf 0))) (.node (.node (.leaf (-152572905918995208492)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 98332681082536442656) (.leaf 0)) (.node (.leaf 1582210979865417896) (.leaf 0))) (.node (.node (.leaf 161787377231048185708) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 24809407538377577164) (.leaf 0)) sdZero1) sdZero2))))))

def specDual7West_c17 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-32661453941610671040)) (.leaf 0)) (.node (.leaf (-58010531729624719612)) (.leaf (-184757600029792233932)))) (.node (.node (.leaf (-91214581577880680684)) (.leaf 0)) (.node (.leaf (-39331376756756856736)) (.leaf (-312107404615778548024)))))
            (.node (.node (.node (.leaf 12311430354497587168) (.leaf 0)) (.node (.leaf 44472158463870137812) (.leaf 19193614686755410544))) (.node (.node (.leaf (-11896468324248749496)) (.leaf 0)) (.node (.leaf (-54701424211856752552)) (.leaf 441753409233727497840)))))
          (.node
            (.node (.node (.node (.leaf (-45642067175203238292)) (.leaf 0)) (.node (.leaf (-41724698701134167644)) (.leaf 58792018816195973584))) (.node (.node (.leaf (-7573665437110848736)) (.leaf 0)) (.node (.leaf 16540665669421431176) (.leaf (-222488902576712171400)))))
            (.node (.node (.node (.leaf 74127116719442645584) (.leaf 0)) (.node (.leaf (-20156263687448970644)) (.leaf (-338100515091707839720)))) (.node sdZero1 (.node (.leaf (-24419358104290933752)) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 61193508308330653308) (.leaf (-164491190377462697680))) (.node (.leaf (-2926737487004038780)) (.leaf 0))) (.node sdZero1 (.node (.leaf (-7509273683608626664)) (.leaf 0))))
            (.node (.node (.node (.leaf 1810259631536410128) (.leaf 150984048327577967432)) (.node (.leaf (-64745279631675803268)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-300719597926667714952))) (.node (.leaf (-11446397015342434920)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-6210948551429369780)) (.leaf 0)) (.node (.leaf 8850597237754681912) (.leaf 49301801431033870176))) (.node sdZero1 (.node (.leaf (-71754124583578661848)) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf 155021840038179541560)) (.node (.leaf (-36784244054901349176)) (.leaf 0))) (.node (.node (.leaf (-16494664979713307096)) (.leaf 0)) sdZero1)))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-125153271780713707816))) (.node (.leaf (-49894182142216075348)) (.leaf 0))) (.node (.node (.leaf (-38389316707724608376)) (.leaf 0)) (.node (.leaf (-12304281123029418304)) (.leaf 49803691467059410784))))
            (.node (.node (.node (.leaf 2291976867876156712) (.leaf 87816420850479966096)) (.node (.leaf (-8926598805566925748)) (.leaf 0))) (.node (.node (.leaf 50303069986726242252) (.leaf 0)) (.node (.leaf 2936373633794557480) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 87877769899417517504) (.leaf 0)) (.node (.leaf (-35328553013505443584)) (.leaf 0))) (.node (.node (.leaf 79375287949793684688) (.leaf 0)) (.node (.leaf (-5744547860777494992)) (.leaf 0))))
            (.node (.node (.node (.leaf 59847414123416597244) (.leaf 305939515006127545320)) (.node (.leaf 30184640813284493504) (.leaf 0))) (.node (.node (.leaf 72732161663804493664) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-27045839791680382900)) (.leaf (-171954094822217051880))) sdZero1) (.node (.node (.leaf 21832847781257609368) (.leaf (-71296341912820969120))) (.node (.leaf (-8922795537980458520)) (.leaf 0))))
            (.node (.node (.node (.leaf 16183498301128540664) (.leaf (-69352725819993121200))) (.node (.leaf 16042235556499128840) (.leaf 0))) (.node (.node (.leaf 5324256676259404120) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-21559936745715189412)) (.leaf (-256922571340964861432))) (.node (.leaf 36224667988032554408) (.leaf 0))) (.node (.node (.leaf 53848520300934591752) (.leaf 0)) sdZero1))
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-5887995849945570520)) (.leaf 0)) (.node (.leaf 72726306383770623860) (.leaf (-27769120519232158108)))) (.node (.node (.leaf (-173732938524876155944)) (.leaf 0)) (.node (.leaf (-22358228602757330776)) (.leaf 299345952707325943524))))
            (.node (.node (.node (.leaf (-27967913053996939560)) (.leaf (-263268411951485962796))) (.node (.leaf (-21562828662563985676)) (.leaf 0))) (.node (.node (.leaf 40975355859728492160) (.leaf 0)) (.node (.leaf (-19444976725575241712)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-71991136847050192848)) (.leaf 3725220726784634976)) (.node (.leaf (-20583903543045974740)) (.leaf 0))) (.node (.node (.leaf (-30955108067833405528)) (.leaf 236819643902197751284)) (.node (.leaf (-10718419898710571560)) (.leaf 0))))
            (.node (.node (.node (.leaf (-6904224499105375012)) (.leaf (-9056224099842185212))) (.node (.leaf 15331928409354529516) (.leaf 0))) (.node (.node (.leaf (-61083920989264451012)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-30096598956996828200)) (.leaf 53085712532303903016)) (.node (.leaf 10706361143365050488) (.leaf 0))) (.node (.node (.leaf (-66763727958198389164)) (.leaf (-174581100301377826920))) (.node (.leaf (-1914474254193855664)) (.leaf 0))))
            (.node (.node (.node (.leaf 9465067342149829468) (.leaf 0)) (.node (.leaf (-30256444845089672888)) (.leaf 0))) (.node (.node (.leaf (-29870135343472321360)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 15374024184983121356) (.leaf 0)) (.node (.leaf (-29242038489829148368)) (.leaf 0))) (.node (.node (.leaf 28241796149568583140) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 27312043390368398880) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-3656559285749333252)) (.leaf (-119752571661068134712))) sdZero1) (.node sdZero1 (.node (.leaf 36636285391411813008) (.leaf 0))))
            (.node (.node (.node (.leaf 7603066720344437748) (.leaf (-9595950511856297704))) (.node (.leaf (-22569681035873862504)) (.leaf 0))) (.node (.node (.leaf (-14355759888521642720)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-8430123959521486284)) (.leaf 46322976748113497808)) (.node (.leaf (-20055744049071786848)) (.leaf 0))) (.node (.node (.leaf (-95016959002584905484)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 42542322362230300064) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 70286677941515402936) (.leaf 0)) (.node (.leaf 57855392003364414616) (.leaf 0))) (.node (.node (.leaf 64064742294913616600) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-18554555122974546168)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-40831518614296208088)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))))

def specDual7West_c18 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 1223488367640515104) (.leaf 0))) (.node (.node (.leaf 2549089172628513324) (.leaf 643879751177259551754)) (.node (.leaf (-23052691617565157984)) (.leaf 0))))
            (.node (.node (.node (.leaf 36457022155946375156) (.leaf 288413888427843025788)) (.node (.leaf (-5412261861725972632)) (.leaf 0))) (.node (.node (.leaf (-17605874730257874532)) (.leaf (-635370378366093777172))) (.node (.leaf (-32370993619095486984)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-149310100277849592584)) (.leaf 0)) (.node (.leaf 30133433362911214128) (.leaf 0))) (.node (.node (.leaf (-58404042050718107352)) (.leaf 0)) (.node (.leaf (-6462792942686864080)) (.leaf 174856874800222942544))))
            (.node (.node (.node (.leaf 35235762001455106308) (.leaf (-96212604210957343474))) sdZero1) (.node (.node (.leaf 23401037202513950360) (.leaf 28759114789663582754)) sdZero1))))
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 2145831432449951632) (.leaf 299927974422496531696))) (.node (.node (.leaf (-59323101655651773660)) (.leaf (-258110460395904801168))) (.node (.leaf 9282985043502413752) (.leaf 0))))
            (.node (.node (.node (.leaf (-10415708170039759924)) (.leaf 0)) (.node (.leaf 10527595310075497496) (.leaf (-27046165772885719936)))) (.node (.node (.leaf 47377695516513670260) (.leaf 337894921457852631920)) (.node (.leaf (-14275084163511437152)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 1814244805467017912) (.leaf (-73069492403991517996))) (.node (.leaf (-34596118513256870840)) (.leaf 0))) (.node (.node (.leaf 16616102836979432976) (.leaf 0)) (.node (.leaf (-48456299058813920768)) (.leaf 0))))
            (.node (.node (.node (.leaf (-46318388420852545340)) (.leaf (-135320693957853173040))) (.node (.leaf (-3382100457552750192)) (.leaf 0))) (.node (.node (.leaf 13789914557974282640) (.leaf 0)) sdZero1)))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-21712137204056224284)) (.leaf 0)) (.node (.leaf 869624472567976) (.leaf 324931651175833404992))) (.node sdZero1 (.node (.leaf (-19078769119637229544)) (.leaf 0))))
            (.node (.node (.node (.leaf (-21172833944835452492)) (.leaf 0)) (.node (.leaf 1867132429494995352) (.leaf (-22395084653697711060)))) (.node (.node (.leaf 7492363967437337516) (.leaf 142385761131418140160)) sdZero1)))
          (.node
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf 315732991482616142292))) (.node (.node (.leaf (-42754003002767635756)) (.leaf 147314008517976499872)) (.node (.leaf 4163438623580887648) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf (-55767873618455247664))) (.node (.leaf 15222003658176427864) (.leaf 0))) (.node (.node (.leaf 19679637987708222888) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-18707603768973377460)) (.leaf 0)) (.node (.leaf 0) (.leaf (-408304114618844601272)))) (.node (.node (.leaf 0) (.leaf (-28232274381365300880))) sdZero1))
            (.node (.node (.node (.leaf 0) (.leaf (-105394574074253924048))) (.node (.leaf (-1980277732311713880)) (.leaf 0))) (.node (.node (.leaf (-57769281747319052216)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-48180775731488954716)) (.leaf (-23926071334573186000))) sdZero1) (.node (.node (.leaf (-4217186891796709640)) (.leaf 0)) sdZero1))
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-9193375952072265172)) (.leaf (-218460213907771896796))) sdZero1) (.node (.node (.leaf 19529225751918682892) (.leaf (-161334378937247044496))) (.node (.leaf (-16924777898875055160)) (.leaf 0))))
            (.node (.node (.node (.leaf 57971625043494786292) (.leaf 0)) (.node (.leaf 22094152963175864544) (.leaf 112474363514457549440))) (.node (.node (.leaf (-30040965154551015620)) (.leaf 56197756905327537568)) (.node (.leaf (-22726384023328413536)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 20517743222933340956) (.leaf 26500240003723604256)) (.node (.leaf 3835629206227445120) (.leaf 0))) (.node (.node (.leaf (-20021391811095631064)) (.leaf (-84773619097794618824))) (.node (.leaf 5943165070902659136) (.leaf 0))))
            (.node (.node (.node (.leaf (-16061816317714626636)) (.leaf (-8207844364112372432))) (.node (.leaf 13442277210854656376) (.leaf 0))) (.node (.node (.leaf 9852477832323985344) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 63150698162852414860) (.leaf 236468553440393146768)) (.node (.leaf (-18326198271037149688)) (.leaf 0))) (.node (.node (.leaf (-2819777475660978328)) (.leaf 0)) (.node (.leaf (-685328130077585120)) (.leaf 0))))
            (.node (.node (.node (.leaf 46134244774779467148) (.leaf 120506050743079508080)) (.node (.leaf 679970606073479400) (.leaf 0))) (.node (.node (.leaf (-15832553582242759544)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 21989202089997183968) (.leaf (-5245221823578216696))) (.node (.leaf (-10568116530284724648)) (.leaf 0))) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 34070160440207043208) (.leaf 91213790198129677344)) (.node (.leaf (-21526338022051129800)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-22116402095873256688))) sdZero1))
            (.node (.node (.node (.leaf 51206754927058256040) (.leaf (-110451014184205089016))) (.node (.leaf 9095010112268588088) (.leaf 0))) (.node (.node (.leaf (-28632200707223608960)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 55870872943257865256) (.leaf 0)) (.node (.leaf 8894458827278645696) (.leaf 0))) (.node (.node (.leaf (-12403072083060331472)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 10875073215201824904) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 48076604047026305088) (.leaf 0)) (.node (.leaf 35991028536690380520) (.leaf 0))) (.node (.node (.leaf 9548227306790979096) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-44712663600326965440)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-29487965505078953576)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))))

def specDual7West_c19 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-155548350261821119236))) (.node (.leaf 38697586973634054360) (.leaf 0))) (.node (.node (.leaf (-121810984279852075836)) (.leaf 0)) (.node (.leaf (-28115220890961433704)) (.leaf (-35253204312186015944)))))
            (.node (.node (.node (.leaf 48538976920966839900) (.leaf 155187200454336342008)) (.node (.leaf (-18091905290221513344)) (.leaf 0))) (.node (.node (.leaf 20110992933233161288) (.leaf 148566174905175152688)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-43742980868070986200)) (.leaf 0)) (.node (.leaf 25337600462608919656) (.leaf (-57939095885990960984)))) (.node (.node (.leaf (-4692956619504938508)) (.leaf 45542640611062734904)) (.node (.leaf (-8514919136462251424)) (.leaf 0))))
            (.node (.node (.node (.leaf 20335955008441621452) (.leaf (-53330777206422332096))) (.node (.leaf (-6651183458581279688)) (.leaf 0))) (.node (.node (.leaf 50022017991889146448) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 24173539671551704368) (.leaf 638835853479337930512)) sdZero1) (.node (.node (.leaf (-6182683263285109816)) (.leaf 0)) (.node (.leaf (-6652561991543719232)) (.leaf 0))))
            (.node (.node (.node (.leaf 51217587339693807584) (.leaf 79211959246549433904)) (.node (.leaf 19274628274357823040) (.leaf 0))) (.node (.node (.leaf 5828387948128110816) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 28702805343145270304) (.leaf 0)) sdZero1) (.node (.node (.leaf (-9359887179888206968)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-20198969399270888752)) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 294080592257375850824)) (.node (.leaf 14234777502085843424) (.leaf 0))) (.node (.node (.leaf (-29575790541984923272)) (.leaf 0)) (.node (.leaf (-14419145458224120112)) (.leaf 0))))
            (.node (.node (.node (.leaf (-3898742950067592432)) (.leaf (-163539041789586970528))) (.node (.leaf 2674681858736421712) (.leaf 0))) (.node (.node (.leaf (-17123072330794274752)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-75097994823444172704))) (.node (.leaf 7151817070123970280) (.leaf 0))) (.node (.node (.leaf 3986284484915771232) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 7095183269974794936) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-11522665211712257408)) (.leaf 76839076916675091480)) (.node (.leaf (-44272422555689614424)) (.leaf 0))) (.node (.node (.leaf 15325318848925589752) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 4686844417382169512) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 2560385804901798872) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 5877301525183096336) (.leaf 0)) (.node (.leaf (-35643601993942790232)) (.leaf 438792586227131781676))) (.node (.node (.leaf (-138023690946998123160)) (.leaf (-207562505494046948032))) (.node (.leaf 43463152019802832864) (.leaf 0))))
            (.node (.node (.node (.leaf 14026618527471488784) (.leaf 0)) (.node (.leaf 36982048975263750240) (.leaf 0))) (.node (.node (.leaf 51174308669921624176) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-42135032892342925664)) (.leaf 15337471946559926480)) (.node (.leaf (-20187472572831722880)) (.leaf 0))) (.node (.node (.leaf 41869032625024703960) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-36672732913866535616)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-96431423907798624640)) (.leaf 175829281368542632752)) (.node (.leaf 14384676825164644392) (.leaf 0))) (.node (.node (.leaf (-29023717900027198888)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 9579165163078178992) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 15438277649445695016) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-84000668879016210912)) (.leaf (-67302893238649506224))) (.node (.leaf 24810196763979153968) (.leaf 0))) (.node (.node (.leaf (-30625949813668277304)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 32831052566219925368) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-15897072867434573448)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 13196676810306547872) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

def specDual7West_c20 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 63049000582887396200) (.leaf 0)) sdZero1) (.node (.node (.leaf 0) (.leaf (-73907511904281310480))) (.node (.leaf (-152462498670167584716)) (.leaf 0))))
            (.node (.node (.node (.leaf 118742985230187702228) (.leaf (-23252732582041901874))) (.node (.leaf 75807457250565450492) (.leaf 0))) (.node (.node (.leaf (-99983750270062762740)) (.leaf 0)) (.node (.leaf 32490506264849732264) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-666384334494044296)) (.leaf 0)) (.node (.leaf 582141616714084804) (.leaf 0))) (.node (.node (.leaf 25549487116064872892) (.leaf 0)) (.node (.leaf 0) (.leaf (-267808416021584549116)))))
            (.node (.node (.node (.leaf 1598670261943513296) (.leaf 0)) (.node (.leaf (-72366489274314528100)) (.leaf (-175899357413762889898)))) (.node (.node (.leaf 29744340884155172900) (.leaf (-56993567411319164066))) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 66905943953713188764) (.leaf 0)) (.node (.leaf 17411093636965166924) (.leaf (-492089931541697588084)))) (.node sdZero1 (.node (.leaf (-38675793739414165344)) (.leaf 0))))
            (.node (.node (.node (.leaf 61378823342223844336) (.leaf 243486135929501239360)) (.node (.leaf (-5987655689585942096)) (.leaf 0))) (.node (.node (.leaf (-40492115672453045004)) (.leaf 187897569686759814412)) (.node (.leaf (-16729324931876766660)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 27730687444025519808) (.leaf 0)) (.node (.leaf 31069931422541792864) (.leaf 289030196200166215940))) (.node (.node (.leaf (-15972136030592448900)) (.leaf (-117364416954182055704))) (.node (.leaf (-36284546298309251732)) (.leaf 0))))
            (.node (.node (.node (.leaf (-28316494949969532628)) (.leaf 0)) (.node (.leaf (-44565665740659482268)) (.leaf 0))) (.node (.node (.leaf 32151895148700951192) (.leaf 0)) sdZero1)))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-18210634361542723400)) (.leaf (-780437071001150333564))) (.node (.leaf 46283030121120690184) (.leaf 0))) (.node (.node (.leaf 57895978347087469052) (.leaf (-56630278773633151068))) (.node (.leaf 14260010209390831124) (.leaf 0))))
            (.node (.node (.node (.leaf (-16051999149117313268)) (.leaf 0)) (.node (.leaf 0) (.leaf 203049095643367419672))) (.node (.node (.leaf 0) (.leaf 138362918148869575804)) (.node (.leaf 5906730333164030236) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 44739719752531046208) (.leaf 0)) (.node (.leaf 33719247017624356628) (.leaf 301990856639368055876))) (.node (.node (.leaf 0) (.leaf 26960539124452244144)) (.node (.leaf (-36649993902947330944)) (.leaf 0))))
            (.node (.node (.node (.leaf 21535562486557113912) (.leaf 328447632353093392536)) (.node (.leaf (-59478057119837751748)) (.leaf 0))) (.node (.node (.leaf 40646922068655696560) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 3636253622174276220) (.leaf 0)) (.node (.leaf (-8495119701278915956)) (.leaf 338413374910478181480))) (.node (.node (.leaf 0) (.leaf 60823182567046961688)) (.node (.leaf (-29782475323418062240)) (.leaf 0))))
            (.node (.node (.node (.leaf 8793444852093077996) (.leaf (-86972984159710091776))) (.node (.leaf (-33302871441478237212)) (.leaf 0))) (.node (.node (.leaf (-48102678344970268152)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node sdZero1 (.node (.leaf (-11639998590582257336)) (.leaf 0))) (.node (.node (.leaf (-46267736061359667264)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-27924848013998888952)) (.leaf 0)) sdZero1) sdZero2)))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 26674723264556102548) (.leaf (-484517879203918184568))) (.node (.leaf (-21957243585220844792)) (.leaf 0))) (.node (.node (.leaf 69157134049265765648) (.leaf 285857102411567945328)) (.node (.leaf (-79405764337795785176)) (.leaf 0))))
            (.node (.node (.node (.leaf (-8996744623952816732)) (.leaf 0)) (.node (.leaf 0) (.leaf (-44930749323726487832)))) (.node (.node (.leaf (-58599276810439747056)) (.leaf (-81103482577527072656))) (.node (.leaf (-21826014520192606288)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-31294470800205648428)) (.leaf (-397673682700437937992))) (.node (.leaf 5017544060789307600) (.leaf 0))) (.node (.node (.leaf (-52410816179255083004)) (.leaf 54784724870882662600)) (.node (.leaf (-32208541947617844032)) (.leaf 0))))
            (.node (.node (.node (.leaf (-15019303744070633928)) (.leaf 0)) (.node (.leaf (-54725605496988616136)) (.leaf 0))) (.node (.node (.leaf 3606666336709355328) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 4793053793214855192) (.leaf 408707718606487828184)) (.node (.leaf 55067545132622950776) (.leaf 0))) (.node (.node (.leaf (-8620006273578943480)) (.leaf (-154625903869597516976))) (.node (.leaf (-38427508992211381976)) (.leaf 0))))
            (.node (.node (.node (.leaf (-47050330483932038504)) (.leaf 141432983139049954904)) (.node (.leaf (-33188461208963221376)) (.leaf 0))) (.node (.node (.leaf 32032359825515833752) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 20253654229703476152) (.leaf (-340464145109044352320))) (.node (.leaf 633219926852514992) (.leaf 0))) (.node (.node (.leaf (-65515280721517446752)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-23651486484307039328)) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 34371326608938451048) (.leaf 0)) (.node (.leaf (-59631300922922170032)) (.leaf 140311155838789449424))) (.node (.node (.leaf 17402303158316034084) (.leaf (-301282813586276444152))) sdZero1))
            (.node (.node (.node (.leaf (-34301401922861650156)) (.leaf (-80757184532055141096))) (.node (.leaf 41063841106974891056) (.leaf 0))) (.node (.node (.leaf 24960388420870001088) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-1156329212632428544)) (.leaf (-96508055745632279600))) (.node (.leaf 10973701409023413296) (.leaf 0))) (.node (.node (.leaf 40891245585556150472) (.leaf 0)) sdZero1))
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 26380347924575596496) (.leaf 110591504067962794872)) (.node (.leaf (-32556122019430976520)) (.leaf 0))) (.node (.node (.leaf 41287841858194160536) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 10482073078560976032) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 889018307491654072) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))))

def specDual7West_c21 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 94338985315010471472) (.leaf 0)) (.node (.leaf 35879779109992006568) (.leaf (-367425097513746611272)))) (.node (.node (.leaf 34289975722241750536) (.leaf (-377996196767925136924))) sdZero1))
            (.node (.node (.node (.leaf 0) (.leaf (-11643823125330007744))) (.node (.leaf 35472333101553891968) (.leaf 0))) (.node (.node (.leaf 94495651478031289420) (.leaf 69196933525460411672)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 25008717106353424204) (.leaf 0)) (.node (.leaf (-39416875340781240488)) (.leaf (-184148858099747163284)))) (.node (.node (.leaf 62993760675879194652) (.leaf 84509018766608176468)) (.node (.leaf 12422303113584524816) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf 22590309703655573988)) (.node (.leaf (-44279631020441599480)) (.leaf 0))) (.node (.node (.leaf 2842491937963612468) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-24516864986843538168)) (.leaf 194961181438078279904)) (.node (.leaf 3060929980226913060) (.leaf 0))) (.node (.node (.leaf 4960456788604855012) (.leaf 0)) (.node (.leaf (-23628449207171489840)) (.leaf 0))))
            (.node (.node (.node (.leaf 17603229459583535160) (.leaf 123204554148965972184)) (.node (.leaf (-47763882702448070756)) (.leaf 0))) (.node (.node (.leaf (-39719064930160400928)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-22064119483597001696)) (.leaf 173848105587783902640)) sdZero1) (.node (.node (.leaf (-68128341587982493476)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-47508562479082483696)) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-45645686998675378604)) (.leaf 0)) (.node (.leaf 145398778046660780) (.leaf 280534412655317153560))) (.node (.node (.leaf 32914549461143117244) (.leaf (-100823283818800499456))) (.node (.leaf 37497873364610230224) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf (-22404923455955168032))) (.node (.leaf (-2587270683755136052)) (.leaf 0))) (.node (.node (.leaf 8399014568608347132) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-7381500298644714844)) (.leaf (-115474503321895404576))) (.node (.leaf (-19450912179317753704)) (.leaf 0))) (.node (.node (.leaf 29355634007640880180) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 36017158093680024420) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 15394113321851212132) (.leaf (-29684821070687556184))) (.node (.leaf 7382903904090118808) (.leaf 0))) (.node (.node (.leaf (-1595594093908091008)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-7130559480651851152)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-23697701926101825588)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 17214471264448558160) (.leaf 0)) sdZero1) (.node (.node (.leaf 78691914481820379132) (.leaf 0)) (.node (.leaf (-84109256026889123728)) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf (-34694895079375739808))) (.node (.leaf (-10713786722055293120)) (.leaf 0))) (.node (.node (.leaf (-50688082270751917012)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-24373108508138182376)) (.leaf 79157870640102331960)) sdZero1) (.node (.node (.leaf (-40075792193811610676)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 1070607531305445780) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-8536266752920360764)) (.leaf 0)) sdZero1) (.node (.node (.leaf 41556419069311155512) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 20233455048812768796) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 36481275868605401376) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 4372923440861950376) (.leaf 0)) (.node (.leaf 19363370913295514432) (.leaf 0))) (.node (.node (.leaf 859467129793260980) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-24723034611914046052)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-22418030434583062768)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-8876979489973016184)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

def specDual7West_c22 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 100450252375845646426)) (.node (.leaf 128916012527567791680) (.leaf 0))) (.node (.node (.leaf 426355543939972213348) (.leaf 0)) (.node (.leaf (-168750706152381076128)) (.leaf 586098192699636087826))))
            (.node (.node (.node (.leaf 8645157639038262108) (.leaf 0)) (.node (.leaf 127117646369084422712) (.leaf 0))) (.node (.node (.leaf (-18236292104827695740)) (.leaf (-80510938133408611114))) (.node (.leaf (-24437252863829242992)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-13570146848312491512)) (.leaf 0)) (.node (.leaf 42406859334424314800) (.leaf 95240747576926770822))) (.node sdZero1 (.node (.leaf 24704241761543556032) (.leaf 0))))
            (.node (.node (.node (.leaf 60106823696520535748) (.leaf (-65194296078576164706))) (.node (.leaf 3076079627931120616) (.leaf 0))) (.node (.node (.leaf 122163881314138198688) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-37896271845842578912)) (.leaf (-75052649924631764408))) (.node (.leaf 18675144817328690152) (.leaf 0))) (.node (.node (.leaf (-45672090028590645372)) (.leaf (-365263937874606666704))) (.node (.leaf (-16252586549228689080)) (.leaf 0))))
            (.node (.node (.node (.leaf 90036155948050308308) (.leaf 0)) (.node (.leaf 33682687576419286912) (.leaf 0))) (.node (.node (.leaf (-32215360245061542396)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-178860762943062451076))) (.node (.leaf (-21431760304581673800)) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-84789337987374417244)) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-7398866973128351404)) (.leaf (-384661191021506184560))) sdZero1) (.node (.node (.leaf 39176402806987486984) (.leaf 0)) (.node (.leaf (-26184093246803520280)) (.leaf 0))))
            (.node (.node (.node (.leaf (-39514163719016253108)) (.leaf 546337956127001029444)) (.node (.leaf 21905670478866073848) (.leaf 0))) (.node (.node (.leaf (-26607161733690523492)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-28508457875288708920)) (.leaf 426249625517579656132)) (.node (.leaf 30458838331661286200) (.leaf 0))) (.node (.node (.leaf (-15264238261910304308)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 7619983671109631080) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 76734867462476574412) (.leaf (-141723104157683276320))) (.node (.leaf (-69691087749971005712)) (.leaf 0))) (.node (.node (.leaf (-12846050300399393192)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 13725405273028873920) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 60096839819941944996) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-30396056244416276836)) (.leaf (-384257722881117518504))) (.node (.leaf 35324213278198504712) (.leaf 0))) (.node (.node (.leaf (-44597449552937672572)) (.leaf 33729344444653976400)) (.node (.leaf 4950103602487669392) (.leaf 0))))
            (.node (.node (.node (.leaf 43127843767373892572) (.leaf 22298793152004843728)) (.node (.leaf 36862820838398587752) (.leaf 0))) (.node (.node (.leaf 8923425253325246140) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 84618436366548907060) (.leaf (-51503104167904061664))) sdZero1) sdZero2)
            (.node (.node (.node (.leaf (-31935514664444187148)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-21554403827833524356)) (.leaf 504490670094645202360)) (.node (.leaf 30335808312405280504) (.leaf 0))) (.node (.node (.leaf (-89150984110672625272)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-27978673954267934572)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 34004610241957311272) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 305931536076116076312)) (.node (.leaf (-48109688715500637192)) (.leaf 0))) (.node (.node (.leaf (-48937548422684008960)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-5859644425367440224)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-8644180366898167832)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 25089974089827054016) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

def specDual7West_c23 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-6273982834925742592)) (.leaf 0)) sdZero1) (.node (.node (.leaf (-107546740294578872604)) (.leaf (-195562755377076756848))) (.node (.leaf (-28206754911510873008)) (.leaf 0))))
            (.node (.node (.node (.leaf 24009904476262925220) (.leaf 196023354946128433828)) (.node (.leaf (-54596860522761005712)) (.leaf 0))) (.node (.node (.leaf 45389644963446952592) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-65346743072739169780))) (.node (.leaf 14136586725937162160) (.leaf 0))) (.node (.node (.leaf 17623203164478513220) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 11258587473759560004) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 2977402689212877040) (.leaf 2228706455307902304)) (.node (.leaf (-21185376445382943040)) (.leaf 0))) (.node (.node (.leaf (-60841352049553755752)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 9512013600222486384) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 453431952774902208) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-26403681165743915472)) (.leaf 70979840358683627488)) sdZero1) (.node (.node (.leaf (-51069838468349716592)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-5725243065736405280)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-3115005158256229640)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 26082794190059875816) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 71812920885415588312) (.leaf 20974481439882149912)) sdZero1) (.node (.node (.leaf (-30059505560696892096)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-39146397096565845160)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-26479174680456698944)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 52538428696667661800) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      sdZero6))

def specDual7West_c24 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-31524500291443698096)) (.leaf 200337907475433267550)) (.node (.leaf (-356867581660001134182)) (.leaf 0))) (.node (.node (.leaf 74704403985502241070) (.leaf (-205750488901551401240))) sdZero1))
            (.node (.node (.node (.leaf 113449706938179402730) (.leaf 0)) (.node (.leaf 1382748602296224678) (.leaf 161980439773372104642))) (.node (.node (.leaf 0) (.leaf (-504479114823124441496))) sdZero1)))
          (.node
            (.node sdZero2 (.node (.node (.leaf 0) (.leaf (-94438555475033240232))) (.node (.leaf 318760880327562448) (.leaf 0))))
            (.node (.node (.node (.leaf 83877174154808712670) (.leaf 0)) (.node (.leaf 31086786473187127322) (.leaf (-116422822182006389368)))) (.node (.node (.leaf 150210015156102404594) (.leaf 0)) (.node (.leaf (-3205057556664345626)) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-27589415378500902544)) (.leaf 0)) (.node (.leaf 0) (.leaf (-172690805499188742824)))) (.node (.node (.leaf (-14669726567077852756)) (.leaf (-334911996249777312148))) (.node (.leaf (-81896402058880439144)) (.leaf 0))))
            (.node (.node (.node (.leaf 170320390698005103076) (.leaf 0)) (.node (.leaf 48699736408175905880) (.leaf 452637806755892138956))) (.node (.node (.leaf (-186346689095023614128)) (.leaf 252397268284075854944)) (.node (.leaf 150008270608070779384) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 55693467680243999104) (.leaf 0)) (.node (.leaf (-122393622539723215404)) (.leaf 5772625879802765728))) (.node (.node (.leaf 121219418422948745488) (.leaf (-23911126957438337720))) (.node (.leaf (-13519619773165213416)) (.leaf 0))))
            (.node (.node (.node (.leaf (-109253464532313952316)) (.leaf 0)) (.node (.leaf (-138462694552122789396)) (.leaf 0))) (.node (.node (.leaf (-33529514329137474004)) (.leaf 0)) sdZero1)))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-659251218299426753708))) (.node (.leaf (-24586344593091990852)) (.leaf 0))) (.node (.node (.leaf 11508186592353972312) (.leaf (-51897598808335627188))) (.node (.leaf (-65933452881097410204)) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf 344311166156643813336)) (.node (.leaf (-114412630439211999344)) (.leaf 0))) (.node (.node (.leaf 213985423795114582800) (.leaf 0)) (.node (.leaf 199380777653723695968) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-102170609549079847744)) (.leaf 322768714610930595380)) (.node (.leaf 46560823522960300780) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 157511489176997567708)) (.node (.leaf (-3655307694747675436)) (.leaf 0))))
            (.node (.node (.node (.leaf (-10659722353636196592)) (.leaf 0)) (.node (.leaf 108953922341093134896) (.leaf 0))) (.node (.node (.leaf 47148564797126792976) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 95868401128763125016) (.leaf (-224840794640629194208)))) (.node (.node (.leaf 185599879382774561328) (.leaf 215294563285631774296)) (.node (.leaf 25803513907599013840) (.leaf 0))))
            (.node (.node (.node (.leaf (-39496558375263208216)) (.leaf (-177280244857306426352))) sdZero1) (.node (.node (.leaf (-95550798068706624368)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-2290282719150045648)) (.leaf (-128849577183086091456))) (.node (.leaf (-56898103555341752920)) (.leaf 0))) (.node (.node (.leaf (-114499672596236078920)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 15720101111443799848) (.leaf 0)) sdZero1) sdZero2)))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 21775161540964080984) (.leaf (-293975067371723890116))) (.node (.leaf 35643237294829877840) (.leaf 0))) (.node sdZero1 (.node (.leaf 0) (.leaf 124908829707009051488))))
            (.node (.node (.node (.leaf 40103606241059134376) (.leaf 0)) (.node (.leaf 29689182770299967432) (.leaf 293803852436833810224))) (.node (.node (.leaf (-98764085151155211224)) (.leaf 0)) (.node (.leaf 13979515608907188640) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-3793386330246107576)) (.leaf 0)) (.node (.leaf 2147996668271645448) (.leaf (-304755847254023213760)))) (.node (.node (.leaf 16147430260391965248) (.leaf 0)) (.node (.leaf 31021265480609435392) (.leaf 0))))
            (.node (.node (.node (.leaf (-41737766945341792808)) (.leaf 170793189657077382504)) (.node (.leaf 42241806461607448392) (.leaf 0))) (.node (.node (.leaf (-42934030706194391272)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 89163168717870664) (.leaf 0)) (.node (.leaf 30240578150333700904) (.leaf 682217938478521473488))) (.node (.node (.leaf (-32452338481018432296)) (.leaf 8729968487752122144)) (.node (.leaf 11934467722932268224) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf 126334535642384704792)) (.node (.leaf (-57131453530738097856)) (.leaf 0))) (.node (.node (.leaf (-17936237741329302736)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 30050639829231349216) (.leaf (-192394638248281765680))) (.node (.leaf 1102557487633994784) (.leaf 0))) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-4128732209986472000)) (.leaf (-18587572385596674416))) (.node (.leaf (-86360387230792980192)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-64735655203236268936))) (.node (.leaf 21811054173733694152) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf (-68194212548736343968))) (.node (.leaf (-2454610210012752040)) (.leaf 0))) (.node (.node (.leaf (-29148179594537116792)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 52778175803873656512) (.leaf (-8171872652506069776))) (.node (.leaf (-71188057458710919912)) (.leaf 0))) (.node (.node (.leaf 32499100584384239328) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 13376684982900192944) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 75315489419062969776) (.leaf 564981915755024848392)) (.node (.leaf 15775718017015746360) (.leaf 0))) (.node (.node (.leaf (-39953491784360482112)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-44434991015521257112)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-46012039175511475184)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))))

def specDual7West_c25 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 40273208980287558984) (.leaf 42855079681236923588)) (.node (.leaf (-10857355075901295704)) (.leaf 0))) (.node (.node (.leaf (-1035772252149930416)) (.leaf 0)) (.node (.leaf (-21462168216121370552)) (.leaf 0))))
            (.node (.node (.node (.leaf 6228023496335349128) (.leaf 0)) (.node (.leaf 8686529790281177200) (.leaf (-188846170360598296156)))) (.node (.node (.leaf 34075820762123387464) (.leaf 120820727237993816480)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-47490416834884092632)) (.leaf 0)) (.node (.leaf (-13995749356653664040)) (.leaf 48296793427546528700))) (.node (.node (.leaf 0) (.leaf (-60081582873638536776))) (.node (.leaf 8823062284993997080) (.leaf 0))))
            (.node (.node (.node (.leaf 38744277452230724384) (.leaf (-126428851199634591024))) (.node (.leaf 19172182947957699136) (.leaf 0))) (.node (.node (.leaf 43470431641610072048) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-28286948818678708896)) (.leaf 0)) (.node (.leaf 17819462808313640896) (.leaf (-182574956594445767880)))) (.node (.node (.leaf (-16027126344409743064)) (.leaf 22687883440086498096)) sdZero1))
            (.node (.node (.node (.leaf 20378461093470824336) (.leaf (-136439908861649527488))) (.node (.leaf (-6352092879756088432)) (.leaf 0))) (.node (.node (.leaf 13265797324207085376) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 8916209379223645816) (.leaf (-9843037795261703904))) (.node (.leaf (-29165580164472029728)) (.leaf 0))) (.node (.node (.leaf (-9777301691747321152)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 12814431767179292288) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 5107978958661627264) (.leaf 0)) (.node (.leaf (-3877024364835817424)) (.leaf (-126903266157764628656)))) (.node (.node (.leaf (-42047773739145232744)) (.leaf (-59054469832854718336))) (.node (.leaf (-20271193223394126256)) (.leaf 0))))
            (.node (.node (.node (.leaf 7711223362845194928) (.leaf (-100625861821221327824))) (.node (.leaf (-11416168951436917824)) (.leaf 0))) (.node (.node (.leaf 22080970535692000352) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-25002406975216130424)) (.leaf 0)) (.node (.leaf (-2461898528661820688)) (.leaf 0))) (.node (.node (.leaf (-2587421794004775992)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 36785427517212640136) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 25304065619370391216) (.leaf 0)) (.node (.leaf (-15264174584533505568)) (.leaf 0))) (.node (.node (.leaf (-17643204889322446088)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-3290284448318547520)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-755315796144799080)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 73485914771249801120) (.leaf 116909331699945587948)) (.node (.leaf 54104068085999132352) (.leaf 0))) (.node (.node (.leaf (-51898151657767070312)) (.leaf 138966691990098685216)) (.node (.leaf 7632087292266752784) (.leaf 0))))
            (.node (.node sdZero1 (.node (.leaf 45626974569431882592) (.leaf 0))) (.node (.node (.leaf 44577206902146924448) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 14034548605744966600) (.leaf (-23424272188060035984))) sdZero1) sdZero2)
            (.node (.node (.node (.leaf 5613819442297986640) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 23376209825139043376) (.leaf 7332568614923710784)) (.node (.leaf 10270150108131205168) (.leaf 0))) (.node (.node (.leaf (-31175977566495059640)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 7116330009552134200) (.leaf 0)) sdZero1) sdZero2))
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-17131473723251677968)) (.leaf 0)) (.node (.leaf 24899830904152273216) (.leaf 0))) (.node (.node (.leaf (-13544165947637023984)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-29749571956581176808)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-4227045390310612632)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 2692687854669509552) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

def specDual7West_c26 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 75203509808066621224) (.leaf 0)) (.node (.leaf 4236825079858776232) (.leaf (-118960477359961489020)))) (.node (.node (.leaf 0) (.leaf 124114786410803039000)) (.node (.leaf 3968069584615024432) (.leaf 0))))
            (.node (.node (.node (.leaf 19539300123830150480) (.leaf (-5436725561501049436))) (.node (.leaf 10310572775123362440) (.leaf 0))) (.node (.node (.leaf (-18066121326863250360)) (.leaf 32271570863962413528)) (.node (.leaf 26456489087936969992) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-76825319248304970984)) (.leaf 0)) (.node (.leaf 27066714523928567280) (.leaf 240130238279422997412))) (.node (.node (.leaf (-37153515071880882992)) (.leaf (-49832285717472268720))) (.node (.leaf 11275979431512765680) (.leaf 0))))
            (.node (.node (.node (.leaf (-11096359383102732576)) (.leaf 4042086343569371072)) (.node (.leaf 25078066850646252272) (.leaf 0))) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 38793498960934433144) (.leaf (-28156195899739858232))) (.node (.leaf (-38857413599297292456)) (.leaf 0))) (.node (.node (.leaf 61112566669733339656) (.leaf 0)) (.node (.leaf 19568337731264968720) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf (-124294810372176184800))) (.node (.leaf 28530365788592209704) (.leaf 0))) (.node (.node (.leaf (-20876436558826400400)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-24889855519961279008)) (.leaf 195080355937824378496)) (.node (.leaf (-3486104902051358136)) (.leaf 0))) (.node (.node (.leaf (-32850077786332392736)) (.leaf 0)) sdZero1))
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-40812634047801433616)) (.leaf 0)) (.node (.leaf 26789248931451470360) (.leaf 167566010029721016432))) (.node (.node (.leaf (-20167965201566004400)) (.leaf (-21002752266595590304))) sdZero1))
            (.node (.node (.node (.leaf 10658444956061972040) (.leaf 0)) (.node (.leaf 3612938635351686488) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 32104013431099492512)) (.node (.leaf 3612938635351686488) (.leaf 0))) (.node (.node (.leaf (-28410316731069399792)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-29220902849643980872)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 69506447979345145968)) (.node (.leaf 38694285508070493416) (.leaf 0))) (.node (.node (.leaf (-29532608218446064056)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-29339670035868292024)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-22519165154290392808)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf (-45268343750744512920)) (.leaf 240375331706218729708))) (.node (.node (.leaf 0) (.leaf (-157793828818103072120))) (.node (.leaf 28216763719420352568) (.leaf 0))))
            (.node (.node (.node (.leaf 56799851940363768008) (.leaf 49609131187627158360)) (.node (.leaf 21344313793762378560) (.leaf 0))) (.node (.node (.leaf 11349836545919717448) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-7639454538560172512)) (.leaf 38450712498240718512)) sdZero1) (.node (.node (.leaf (-6795956994347038032)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-15273481529960444272)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 29621442874080955464) (.leaf 0)) (.node (.leaf (-10219716488023194448)) (.leaf 0))) (.node (.node (.leaf 24930158901992902808) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-1580838111832844552)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 907167399130050720) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 20784979266956410480) (.leaf 0)) (.node (.leaf 39897653590961330720) (.leaf 0))) (.node (.node (.leaf 33683309931995907568) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 34892430398094156176) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-10065500426586916456)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 31060437362844677408) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

def specDual7West_c27 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-13876873145632883104)) (.leaf 0)) (.node (.leaf (-15125047785932505656)) (.leaf 43588384591169954948))) (.node (.node (.leaf 29948706610830186896) (.leaf (-146848386002981758864))) (.node (.leaf (-27090115396110741256)) (.leaf 0))))
            (.node (.node (.node (.leaf 64269131955341484640) (.leaf (-212692134404479368348))) (.node (.leaf (-14634151092234511032)) (.leaf 0))) (.node (.node (.leaf 54924748501238215304) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-33169112579737105656)) (.leaf 147349153332326017364)) (.node (.leaf (-14634151092234511032)) (.leaf 0))) (.node (.node (.leaf (-24140374466599399280)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-47070145299790996392)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-5175405536714438232)) (.leaf 60581361869726691512)) (.node (.leaf 3215471858582193456) (.leaf 0))) (.node (.node (.leaf (-7730482798164639528)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-45605477129290951672)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-246753053135267960)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-7966780819394184640)) (.leaf 7959259936158609376)) (.node (.leaf (-19458815972453516192)) (.leaf 0))) (.node (.node (.leaf (-3527734821927876984)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-4351815651718309864)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-26890426290796186200)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        sdZero5))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-46007525740754127312)) (.leaf 39878583337055941228)) (.node (.leaf (-87884619999848629696)) (.leaf 0))) (.node (.node (.leaf (-24047006893346831248)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 8293759447410868000) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-10355809881768242536)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-14267345729309864448)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-12103846547082255176)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)))

def specDual7West_c28 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-31524500291443698096)) (.leaf 0)) (.node (.leaf 228694972467596305776) (.leaf 0))) (.node (.node (.leaf (-136785051776060739300)) (.leaf 126228444137227912506)) (.node (.leaf (-185750356095946217216)) (.leaf 0))))
            (.node (.node (.node (.leaf 132480139708885690840) (.leaf 0)) (.node (.leaf (-89419420311927377024)) (.leaf (-627512197671045866102)))) (.node (.node (.leaf 98077403213832740316) (.leaf 0)) (.node (.leaf (-4292010134539337936)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 139363920052841268448) (.leaf 0)) (.node (.leaf (-24224657392175674640)) (.leaf 231128780653774084416))) (.node sdZero1 (.node (.leaf 85999477491032348516) (.leaf 0))))
            (.node (.node (.node (.leaf (-101669723765788712224)) (.leaf 121269855056507448076)) (.node (.leaf 84278518916776955268) (.leaf 0))) (.node (.node (.leaf (-14440232243481622760)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-39785512941067574696)) (.leaf 0)) (.node (.leaf 0) (.leaf (-11000484951072081384)))) (.node (.node (.leaf 10126580668025896948) (.leaf 100089490455278002652)) (.node (.leaf 37387694440981428712) (.leaf 0))))
            (.node (.node (.node (.leaf (-42491825962753902212)) (.leaf 145950771265101967932)) (.node (.leaf 31249950769842532080) (.leaf 0))) (.node (.node (.leaf (-80350082645263377288)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-279720430697150306400))) sdZero1) (.node (.node (.leaf 84887738533743131716) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 65558567397435847316) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 57434513011850035496) (.leaf (-791475941910819761736))) (.node (.leaf (-102664929966259177120)) (.leaf 0))) (.node sdZero1 (.node (.leaf 13117811912170820104) (.leaf 0))))
            (.node (.node (.node (.leaf 75124608480235709648) (.leaf 0)) (.node (.leaf 9885816630838474432) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-52551639478016557144)) (.leaf (-156447179013585037064))) (.node (.leaf 9885816630838474432) (.leaf 0))) (.node (.node (.leaf 43280521996835720280) (.leaf 0)) sdZero1))
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 863145006133797076768)) (.node (.leaf 2351475771821847256) (.leaf 0))) (.node (.node (.leaf (-1462824212902954000)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-21656971929102252208)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 76071134305488753248) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 27634612205057121384) (.leaf 0)) (.node (.leaf 17357366794214397856) (.leaf 0))) (.node (.node (.leaf 37602277698360649408) (.leaf 232523834099870259888)) (.node (.leaf 5450937038446789920) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf 76620775198893957080)) (.node (.leaf (-30217538858938193960)) (.leaf 0))) (.node (.node (.leaf 47965305907463405128) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-72821120135873705032))) (.node (.leaf (-21121014054438005208)) (.leaf 0))) (.node (.node (.leaf 40202987855426041680) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 21551084755701536112) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-33326100808449746992)) (.leaf 102959424415467746560)) (.node (.leaf 5607016421164397168) (.leaf 0))) (.node (.node (.leaf 12071641724789584288) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-33206826976666541312)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-32279584776109661048)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 57482425703251855432) (.leaf 0)) (.node (.leaf 33153572637141897520) (.leaf 0))) (.node (.node (.leaf 50240958320414142328) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-31704048192119648656)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-2247252040921537560)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        sdZero5)))

def specDual7West_c29 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 10638874862107518728) (.leaf 114493695333200198640)) (.node (.leaf (-15024787370942306064)) (.leaf 0))) (.node (.node (.leaf (-86341547589850112488)) (.leaf (-88513108133199178352))) sdZero1))
            (.node (.node (.node (.leaf 0) (.leaf 77969974447692508768)) (.node (.leaf 2851933468908920424) (.leaf 0))) (.node (.node (.leaf (-27618035012657359104)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-153061489990019079216))) (.node (.leaf 2851933468908920424) (.leaf 0))) (.node (.node (.leaf (-22030542525930943408)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 69280265293940784904) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 7660319190956481944) (.leaf (-107245839961800494032))) (.node (.leaf 6855760421144918160) (.leaf 0))) (.node (.node (.leaf 35300818518519777728) (.leaf 0)) sdZero1))
            sdZero3)
          (.node
            (.node (.node (.node (.leaf (-8526576747481355320)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf (-7406367122721618896)) (.leaf 0))) (.node (.node (.leaf (-19961633606151066048)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 6349968206484235640) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 32174248985679475824) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-18984688017131871904)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-7422001698105081152)) (.leaf (-47486672719435057888))) (.node (.leaf 99352168965466164992) (.leaf 0))) (.node (.node (.leaf (-39884340965096550016)) (.leaf 0)) sdZero1))
            sdZero3)
          (.node
            (.node (.node (.node (.leaf 29660160072343671112) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-14083697912657499584)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 12809942787349092168) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)))

def specDual7West_c30 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-72550921794827941976)) (.leaf 269143855259374966032)) sdZero1) (.node (.node (.leaf (-285234659111202859840)) (.leaf (-186529149865758577024))) (.node (.leaf (-21757947808485129856)) (.leaf 0))))
            (.node (.node (.node (.leaf 89503455765824168768) (.leaf 189255772300521008704)) (.node (.leaf (-64574784362629149896)) (.leaf 0))) (.node (.node (.leaf 1876125937944476296) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 56370541671607789176) (.leaf (-317024065040320552368))) (.node (.leaf (-13255494794408442152)) (.leaf 0))) (.node (.node (.leaf 123941025669669794608) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 28566479770582684208) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 135315504591992737440)) (.node (.leaf 9927142316119890544) (.leaf 0))) (.node (.node (.leaf (-2102110357317517696)) (.leaf 0)) sdZero1))
            sdZero3)
          (.node
            (.node (.node (.node (.leaf (-46446208180204303544)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 70392360527706803936) (.leaf 40838587246635982368)) (.node (.leaf 22140144162338352000) (.leaf 0))) (.node (.node (.leaf 32514715360682288064) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-26322352082525133048)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 9484141016466309272) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 14840551154017987200) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 96885588032863533512) (.leaf 95517166476953847168)) (.node (.leaf 64858359069442481728) (.leaf 0))) (.node (.node (.leaf 10315635609428076864) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-18561124086265497504)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 56354132205562000) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-14545743222128222344)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 28871898710662479248) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)))

def specDual7West_c31 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf (-56281710123770159536)) (.leaf 0))) (.node (.node (.leaf (-808006055997751768)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 17201156945340622104) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-53785479561172701872)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 12754168413912563248) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 27761187813217040640) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 19400764648208099360) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)
      sdZero6))

def specDual7West_c32 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 176997515700915241714) (.leaf 0))) (.node (.node (.leaf (-238472978184579776666)) (.leaf 0)) (.node (.leaf (-384064837534954147002)) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf 7456872182252765032)) sdZero1) (.node (.node (.leaf 0) (.leaf 518487340914764055844)) (.node (.leaf (-289327973085651036038)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 126253940519894550602) (.leaf 0)) (.node (.leaf 0) (.leaf 446723032475271617292))) (.node sdZero1 (.node (.leaf 398615155500658994256) (.leaf (-128455677720528370532)))))
            (.node (.node (.node (.leaf 0) (.leaf (-115642813467342221128))) sdZero1) (.node (.node (.leaf 200913605252954147070) (.leaf 0)) (.node (.leaf (-14954657411961708660)) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-180409124432596584424)) (.leaf 0)) sdZero1) (.node sdZero1 (.node (.leaf 0) (.leaf 109693083329422824422))))
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf (-393300781715981954935)))) (.node (.node (.leaf (-57912906935567750212)) (.leaf 0)) (.node (.leaf 0) (.leaf (-169371046220725712383))))))
          (.node
            (.node sdZero2 (.node (.node (.leaf (-202712060187376513044)) (.leaf 0)) (.node (.leaf 0) (.leaf (-319968097667086481978)))))
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf (-48359455617453229327)))) (.node (.node (.leaf (-72756639920953117504)) (.leaf 446765291991393612519)) (.node (.leaf (-115369556874486316144)) (.leaf 0)))))))
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 564551463738419049648) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-48523324495881713674)) (.leaf 0)) (.node (.leaf 0) (.leaf (-162012823977892479516)))) (.node sdZero1 (.node (.leaf (-55113836833394199866)) (.leaf (-219727537078923590424))))))
          (.node
            (.node (.node (.node (.leaf (-36717689070505286094)) (.leaf (-193370849036462366378))) sdZero1) sdZero2)
            (.node (.node (.node (.leaf 0) (.leaf 113627161613561144142)) (.node (.leaf (-225301830329366303828)) (.leaf 0))) (.node sdZero1 (.node (.leaf 263618723428683159426) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 188653900933094616038)) sdZero1) (.node (.node (.leaf (-198002025758361500246)) (.leaf 135223116841383404986)) (.node (.leaf (-351437182626018140268)) (.leaf 0))))
            (.node (.node sdZero1 (.node (.leaf (-154031397728688845884)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-511966499354385563168))) (.node (.leaf (-163687824784757716062)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-29851502025616512882)) (.leaf 0)) (.node (.leaf (-223016480688149160770)) (.leaf 168521914421426980956))) (.node sdZero1 (.node (.leaf 54436177084949128332) (.leaf 0))))
            (.node sdZero2 (.node (.node (.leaf 21243199552175077652) (.leaf 0)) sdZero1))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 34393878734320001326) (.leaf 0)) (.node (.leaf 138864489304653245836) (.leaf 0))) (.node sdZero1 (.node (.leaf 0) (.leaf 498283924263186514510))))
            (.node (.node sdZero1 (.node (.leaf (-192331811914867920608)) (.leaf (-302028641400299923790)))) (.node (.node (.leaf 170913620116365975052) (.leaf (-497035670360853333026))) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-20780957137018703344)) (.leaf (-538811198161101968192))) sdZero1) (.node (.node (.leaf 57864459796257631890) (.leaf 0)) (.node (.leaf (-144576996831490150796)) (.leaf 8238504209591944846))))
            (.node (.node (.node (.leaf 14256236422725480190) (.leaf 377144643172281980452)) (.node (.leaf (-275027788979914624174)) (.leaf 0))) (.node (.node (.leaf (-158466300595423019652)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-95591573214061217660)) (.leaf 0)) (.node (.leaf (-64472050390185182742)) (.leaf 0))) (.node sdZero1 (.node (.leaf 0) (.leaf 128683927248524152898))))
            (.node (.node (.node (.leaf (-268964054973777993820)) (.leaf 0)) (.node (.leaf (-461882490341634584540)) (.leaf 0))) (.node (.node (.leaf 70856174202682275680) (.leaf 183994873447738173672)) (.node (.leaf 150070081302799264092) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-30137146087508308974)) (.leaf 0)) (.node (.leaf (-417072250262511805104)) (.leaf (-5834792022626168092)))) (.node (.node (.leaf 53097198832552730464) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 0) (.leaf (-190479037106060555846))) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 111282178539803500542) (.leaf 0)) (.node (.leaf (-170820207174031124808)) (.leaf 86979550193887502782))) (.node (.node (.leaf (-66994481873029137470)) (.leaf 0)) (.node (.leaf 0) (.leaf (-103952992898753517820)))))
            (.node (.node (.node (.leaf (-172518134202864069104)) (.leaf 0)) sdZero1) (.node (.node (.leaf 0) (.leaf 585118047260604766426)) (.node (.leaf 32960927713446857924) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-153383231405112529216)) (.leaf 218721410071078505412)) (.node (.leaf 416928844518349779670) (.leaf 0))) (.node (.node (.leaf 55407385168652368970) (.leaf 0)) (.node (.leaf 173533489211011101576) (.leaf 0))))
            (.node (.node (.node (.leaf (-176768586159116916636)) (.leaf 0)) (.node (.leaf (-5441914040953067764)) (.leaf 0))) sdZero2)))
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf 254060900654544201906))) (.node (.node (.leaf 0) (.leaf (-314649235965659334830))) (.node (.leaf 196368123333424002632) (.leaf 0))))
            (.node (.node sdZero1 (.node (.leaf (-251574524548355038338)) (.leaf 0))) (.node (.node (.leaf (-36593313569200840170)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node sdZero1 (.node (.leaf 15226415319294779956) (.leaf 0))) (.node (.node (.leaf (-155619270487669745632)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 50308141462621194048) (.leaf 0)) sdZero1) sdZero2))))))

def specDual7West_c33 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-105138296876325375504)) (.leaf 859183792132637930885)) (.node (.leaf 43619102217541873451) (.leaf 0))) (.node (.node (.leaf (-614882612316676531918)) (.leaf 0)) (.node (.leaf (-270210253899971528818)) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf (-676399429372473927420))) sdZero1) (.node (.node (.leaf 149457586055542402700) (.leaf 0)) (.node (.leaf 0) (.leaf (-15649670116971232257))))))
          (.node
            (.node (.node (.node (.leaf (-99252718642290090455)) (.leaf 0)) sdZero1) (.node (.node (.leaf 0) (.leaf (-350473818950739331183))) (.node (.leaf 324716271399692882707) (.leaf 0))))
            (.node (.node (.node (.leaf (-247333412694349691679)) (.leaf 0)) (.node (.leaf 0) (.leaf (-427258033839352308873)))) (.node (.node (.leaf 0) (.leaf 604088448395899794791)) (.node (.leaf (-366302687221123577288)) (.leaf 0))))))
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 429391977565422717866) (.leaf 15211557937924292373))) (.node (.node (.leaf 140554502265299669601) (.leaf 240806185623853728637)) sdZero1))
            (.node (.node (.node (.leaf (-38404988607832456919)) (.leaf 0)) (.node (.leaf 0) (.leaf 18742147542424333013))) (.node sdZero1 (.node (.leaf 82359382495620062413) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 48158953994036112733) (.leaf 0)) (.node (.leaf (-285214642228779119152)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 157397904045635285537)) (.node (.leaf (-77199843693935214075)) (.leaf 0))))
            (.node (.node (.node (.leaf 53831408629861295182) (.leaf 0)) sdZero1) (.node (.node (.leaf (-44552024334805820569)) (.leaf 0)) sdZero1)))))
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf 8142684221464265609))) (.node (.node (.leaf 0) (.leaf (-774807966165055035236))) (.node (.leaf 504014937237380477828) (.leaf 0))))
            (.node sdZero2 (.node (.node (.leaf (-2100399051927756128)) (.leaf 376038902114770973824)) (.node (.leaf (-234444475484726036908)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 137750959862872966812) (.leaf (-257832821970922899138))) (.node (.leaf 53787679398370118172) (.leaf 0))) (.node (.node (.leaf 79608774627929167286) (.leaf 52481050792209791092)) sdZero1))
            (.node (.node (.node (.leaf 0) (.leaf 350439765018940330306)) sdZero1) (.node (.node (.leaf (-175810842242721407758)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 62397281365183494064) (.leaf 0)) (.node (.leaf 210760299051176991652) (.leaf 0))) (.node (.node (.leaf 211284327233395959204) (.leaf 84768225434229082396)) (.node (.leaf 46737393487424455476) (.leaf 0))))
            (.node (.node (.node (.leaf 144001446361789990372) (.leaf 20428381088972899840)) sdZero1) (.node (.node (.leaf (-9284970025803414024)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-120639148521169626152))) sdZero1) (.node (.node (.leaf (-94242147557932871038)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-113186381011978995598)) (.leaf 0)) sdZero1) sdZero2)))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 76301745895737695630) (.leaf 0)) (.node (.leaf 492373082608914147193) (.leaf 0))) (.node (.node (.leaf (-48794698357970734479)) (.leaf 41409806951154547823)) sdZero1))
            (.node sdZero2 (.node (.node (.leaf 8458502101801751785) (.leaf 1059659961034039794)) (.node (.leaf 15080365147324428975) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 107228454737082556578) (.leaf 7764002441720366992)) sdZero1) (.node (.node (.leaf (-66320302084753246076)) (.leaf (-203435427697618443360))) sdZero1))
            (.node (.node (.node (.leaf 218982772950284752264) (.leaf (-78768923008360006076))) sdZero1) (.node (.node (.leaf 102939837450607249986) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-60829869485269284256)) (.leaf 189588993287799022292)) sdZero1) (.node (.node (.leaf (-114551298300431924264)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 0) (.leaf (-30014645145397900192))) (.node (.leaf 202087638582543149208) (.leaf 0))) sdZero2))
          (.node
            (.node sdZero2 (.node (.node (.leaf 68900329735884730722) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 5881868867166606226) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 67862595185199953778) (.leaf 27204549800425192871)) sdZero1) (.node (.node (.leaf (-179133936488364943182)) (.leaf (-175906630015813344116))) (.node (.leaf (-68780931233421696820)) (.leaf 0))))
            (.node (.node (.node (.leaf 87003936616528411192) (.leaf (-212508543960612380206))) sdZero1) (.node (.node (.leaf 188337629518365136296) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node sdZero1 (.node (.leaf (-108605453605105922860)) (.leaf 0))) (.node (.node (.leaf (-48423020478064578880)) (.leaf 0)) sdZero1))
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-8077691933616038892)) (.leaf 0)) (.node (.leaf 27254221684159175644) (.leaf 0))) (.node (.node (.leaf (-12036921260063823872)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-111804163276027892488)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-11122586946069397296)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))))

def specDual7West_c34 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 25507757651736530732) (.leaf 11967385471937057161)) (.node (.leaf (-102191117906247022540)) (.leaf 0))) (.node (.node (.leaf (-409982867325446122680)) (.leaf (-450963638261803427568))) sdZero1))
            (.node (.node (.node (.leaf (-109784196623193191020)) (.leaf 0)) (.node (.leaf 81680108118027505436) (.leaf 0))) (.node (.node (.leaf (-253708300887256049488)) (.leaf (-66723151046614281132))) sdZero1)))
          (.node
            (.node sdZero2 (.node (.node (.leaf 112347675040974341736) (.leaf (-174468516728131630004))) sdZero1))
            (.node (.node (.node (.leaf 68216976238766573648) (.leaf 301384916604698089580)) (.node (.leaf (-410880893554189717928)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-53486753032397916960))) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-22539933507514988324)) (.leaf 0)) (.node (.leaf 0) (.leaf (-428837924070221328464)))) (.node (.node (.leaf 0) (.leaf 331551265912156670380)) sdZero1))
            (.node (.node (.node (.leaf 0) (.leaf (-160922122322687916716))) (.node (.leaf 62012048617968913024) (.leaf 0))) (.node (.node (.leaf 118211884245156353516) (.leaf 548411067508237332552)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-56548202406555782400)) (.leaf 0)) (.node (.leaf 142325388633555202748) (.leaf 620492036342019072156))) sdZero2)
            (.node (.node (.node (.leaf 32822803372462216268) (.leaf (-317094423404792255308))) (.node (.leaf 11510811364885950480) (.leaf 0))) (.node (.node (.leaf 156858991727712114592) (.leaf 0)) sdZero1)))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 155803122544220722448) (.leaf 260143690589861182611)) (.node (.leaf 54338131790199847336) (.leaf 0))) (.node (.node (.leaf (-503580219818212914820)) (.leaf (-626574117855073096872))) sdZero1))
            (.node (.node (.node (.leaf 290651247360456446168) (.leaf (-419683701779404512828))) sdZero1) (.node (.node (.leaf 443310256305077366636) (.leaf 396094495424807039248)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 13493149572117115808) (.leaf 270289157708003779388)) sdZero1) (.node (.node (.leaf 196665482497988816792) (.leaf 0)) (.node (.leaf 442563684770006701444) (.leaf 0))))
            (.node (.node (.node (.leaf (-74468480633922898224)) (.leaf (-143765952559092863188))) sdZero1) (.node (.node (.leaf 153953703151909105652) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf (-207444526768286901544)))) (.node (.node (.leaf (-361702894881378311624)) (.leaf 0)) (.node (.leaf (-554884609160098747952)) (.leaf 0))))
            (.node (.node (.node (.leaf 673986738827387502028) (.leaf 0)) (.node (.leaf 673620530085362636804) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf 150518270118354202056) (.leaf (-565897422016620857168))) sdZero1) (.node (.node (.leaf 386514967463442491832) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-168835027194831068872)) (.leaf 0)) sdZero1) sdZero2)))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-34426881251349059452)) (.leaf (-574658856447530959417))) sdZero1) (.node sdZero1 (.node (.leaf (-486719764750666961020)) (.leaf 449195036990397315184))))
            (.node (.node (.node (.leaf 384039328729994444044) (.leaf 0)) (.node (.leaf (-81030290949032921232)) (.leaf 0))) (.node (.node (.leaf 181005463736135081316) (.leaf 0)) (.node (.leaf 122403256928957726596) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-141430286854703362564)) (.leaf 0)) (.node (.leaf 6897400256848167752) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-7516988002531970504))) (.node (.leaf 20325651602735575424) (.leaf 0))))
            (.node (.node (.node (.leaf (-78662534492314753192)) (.leaf (-217278006260923338284))) (.node (.leaf 89135250696223322540) (.leaf 0))) (.node (.node (.leaf (-49247375333701304756)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 86072423260223485392) (.leaf 0)) (.node (.leaf 186305016765301900508) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-372641824873545809760))) (.node (.leaf 183309328115179782812) (.leaf 0))))
            (.node (.node (.node (.leaf (-170786237683663251544)) (.leaf 74711180475010533260)) (.node (.leaf (-202384196730366742248)) (.leaf 0))) (.node (.node (.leaf (-50269289449068232028)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 55192608423652880676) (.leaf (-99912342150568578356))) (.node (.leaf 380358171204621528736) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf 54028703660433868192) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-45369052794542310872)) (.leaf 0)) (.node (.leaf 0) (.leaf 135310021567284070871))) (.node (.node (.leaf 71200415407889950412) (.leaf (-229180214658845372648))) (.node (.leaf 288690206531491262972) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf 240600902932898014016)) sdZero1) (.node (.node (.leaf (-77289576968669426336)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-95005728479178677948)) (.leaf 187123434612689527128)) (.node (.leaf (-105259388237401197164)) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf 34629905684231344528) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-100157136367523681656)) (.leaf (-100861661968085995528))) (.node (.leaf 190782655075023528968) (.leaf 0))) (.node (.node (.leaf 140874371332513358544) (.leaf 0)) sdZero1))
            sdZero3)
          (.node
            (.node (.node (.node (.leaf (-136373170809868186944)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))))

def specDual7West_c35 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 96970404443931189672) (.leaf 0)) (.node (.leaf 0) (.leaf 26041376864366208418))) (.node (.node (.leaf 0) (.leaf (-326118691065513984336))) (.node (.leaf 374956796607696163060) (.leaf 0))))
            (.node (.node (.node (.leaf 15973365540128691416) (.leaf 0)) (.node (.leaf 0) (.leaf 246702735924505328500))) (.node (.node (.leaf 6525131533156903832) (.leaf (-479805115480219155028))) (.node (.leaf 289475856644331182460) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 39229026004768717044) (.leaf 350724229019159044068)) sdZero1) (.node (.node (.leaf 0) (.leaf (-8307121206017719668))) (.node (.leaf 159234929887360759128) (.leaf 0))))
            (.node (.node (.node (.leaf (-59698637087523111876)) (.leaf (-25608728270664900920))) sdZero1) (.node (.node (.leaf 68827094655713855576) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-855641239817784064)) (.leaf 26556825995425261200)) (.node (.leaf (-344054802611179042184)) (.leaf 0))) (.node (.node (.leaf (-69479429519673333920)) (.leaf 0)) (.node (.leaf (-200792093133554477232)) (.leaf 0))))
            (.node (.node (.node (.leaf 130143819596539352188) (.leaf 169136943481868331736)) (.node (.leaf 136369308164110654516) (.leaf 0))) (.node (.node (.leaf (-72852784422515067608)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 49924994221165795752)) (.node (.leaf 192237894042783112456) (.leaf 0))) (.node (.node (.leaf (-22094502764704289912)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-166312996435635367896)) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-118756903725587319208)) (.leaf 0)) sdZero1) (.node (.node (.leaf 230771148862877715316) (.leaf 279367375175624120752)) sdZero1))
            (.node (.node (.node (.leaf (-348413788735603450688)) (.leaf (-156875683589124894080))) (.node (.leaf (-305424353549718412564)) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-140554842707767202216)) (.leaf 47013054757926311312)) (.node (.leaf (-417679334910118007264)) (.leaf 0))) (.node (.node (.leaf (-186916346428710749332)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 115870983215377396812) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-34500424881827536460)) (.leaf (-50103325720786679344))) (.node (.leaf (-583882250486096592260)) (.leaf 0))) (.node (.node (.leaf 22626585449964939184) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-215453405222536551416)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-109417527017739464224)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 100385815413347776680) (.leaf 0)) (.node (.leaf 0) (.leaf 99254163346023863500))) (.node (.node (.leaf 161087330000489761408) (.leaf 0)) (.node (.leaf 14776031066022533296) (.leaf 0))))
            (.node (.node (.node (.leaf (-157801999690110550004)) (.leaf 0)) (.node (.leaf (-436615104952726529844)) (.leaf 0))) (.node (.node (.leaf 43347216375534027776) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-10861615989420312272)) (.leaf 106963096219890230352)) sdZero1) (.node (.node (.leaf (-149638584495073698720)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 186177504996047974528) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 8536204458619358976) (.leaf 38533228107371148320)) (.node (.leaf (-44473284461431452744)) (.leaf 0))) (.node (.node (.leaf (-61942102328869042528)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 148252225551082980160) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 84125678105183988480) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 22204718193191691704) (.leaf 225214116544000048864)) (.node (.leaf 35868422461593769440) (.leaf 0))) (.node (.node (.leaf 78569879911732318048) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 129770442778321951696) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 20194697363725881248) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 9959629941410812344) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

def specDual7West_c36 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-34306325559938238120)) (.leaf 0)) (.node (.leaf 251291953652106763620) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-397963496658070621470))) sdZero1))
            (.node (.node (.node (.leaf 183380884834871111858) (.leaf 0)) sdZero1) (.node (.node (.leaf 247697776112980864470) (.leaf 0)) (.node (.leaf 409972330713665810782) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-139521717173968261744)) (.leaf 0)) (.node (.leaf 0) (.leaf (-7559468094841246892)))) (.node sdZero1 (.node (.leaf (-242166706819661765478)) (.leaf 0))))
            (.node (.node (.node (.leaf (-37305591066232224814)) (.leaf 0)) (.node (.leaf 0) (.leaf (-45649024035493727968)))) (.node (.node (.leaf 18898435342502778144) (.leaf 0)) (.node (.leaf (-178578791568551456788)) (.leaf 0))))))
        (.node
          (.node
            (.node (.node (.node (.leaf 276804202924523581312) (.leaf 385153976309368796400)) sdZero1) (.node sdZero1 (.node (.leaf 444349081977932577520) (.leaf (-327223715625757722656)))))
            (.node (.node (.node (.leaf 0) (.leaf (-160836884096675035100))) sdZero1) (.node (.node (.leaf 249228352041325614870) (.leaf 106879888664722354588)) (.node (.leaf 142779172972441617674) (.leaf 0)))))
          (.node
            (.node (.node sdZero1 (.node (.leaf 63136015327690460952) (.leaf 64613166727864808760))) (.node (.node (.leaf 0) (.leaf 203715270115649539896)) sdZero1))
            (.node (.node (.node (.leaf 3066063581208045344) (.leaf (-65351106103757218184))) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-139403285471230204224)) (.leaf 0)) (.node (.leaf (-114224994129486419632)) (.leaf 0))) (.node (.node (.leaf 286019637168235186784) (.leaf 151317264005603946128)) sdZero1))
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf 238222069351266021528))) (.node (.node (.leaf 0) (.leaf (-92352079756110139584))) (.node (.leaf 135192377777643852888) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-140149252387942552864)) (.leaf (-276940313807707102224))) (.node (.leaf (-249844429092160475352)) (.leaf 0))) (.node (.node (.leaf (-35938141008163526032)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 80976579279044401064) (.leaf 0)) (.node (.leaf (-103811044316603950296)) (.leaf 0))) (.node (.node (.leaf 2663510830488758944) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf (-323481283628199347216)) (.leaf (-109448383921919438888)))) (.node (.node (.leaf 74181241477186554824) (.leaf 0)) (.node (.leaf (-198648544762542614728)) (.leaf 0))))
            (.node (.node (.node (.leaf 188057093166703041808) (.leaf (-132976548526220032064))) (.node (.leaf 287863400858845173944) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf 97629036118654364144) (.leaf (-247134651259356827280))) (.node (.leaf 21469041254089999992) (.leaf 0))) (.node (.node (.leaf (-47310976947456051784)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 71204082684792227496) (.leaf 0)) sdZero1) sdZero2)))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 55615231177956092480) (.leaf 0)) (.node (.leaf 14040757928152404368) (.leaf (-845740170097018649440)))) (.node (.node (.leaf 253093919447609310652) (.leaf 0)) (.node (.leaf (-74570854267706992996)) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf 490042399013719088232)) sdZero1) (.node (.node (.leaf (-104216305704058666876)) (.leaf 0)) (.node (.leaf (-17239411302579934092)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-326422541048411152024)) (.leaf 0)) (.node (.leaf 0) (.leaf 552396257363629222384))) (.node (.node (.leaf (-517176855273185313784)) (.leaf (-233856868203469059528))) (.node (.leaf (-65503519477383635048)) (.leaf 0))))
            (.node (.node (.node (.leaf (-126186393795064904904)) (.leaf 12833169874196335936)) sdZero1) (.node (.node (.leaf 54206719247385838528) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 131337023328711364936) (.leaf 440834387002355113792)) (.node (.leaf (-199274823897352957424)) (.leaf 0))) (.node (.node (.leaf (-280232645721781653032)) (.leaf (-497743037098077334432))) sdZero1))
            (.node (.node (.node (.leaf (-45463216889428964176)) (.leaf 190379332205427707616)) (.node (.leaf (-144253770973371905248)) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf 337307073623155703536) (.leaf (-225427261059349764288))) (.node (.leaf 705033265571916255616) (.leaf 0))) (.node (.node (.leaf 296667877627384338144) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-293156972687129027984)) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 1118786363737726061520) (.leaf 0))) (.node (.node (.leaf (-195497801567097489008)) (.leaf 459106052794407237744)) (.node (.leaf (-473511765214888008560)) (.leaf 0))))
            (.node (.node (.node (.leaf (-160179104899565682288)) (.leaf (-427995419081893847136))) (.node (.leaf (-515462672348387538448)) (.leaf 0))) (.node (.node (.leaf 360955529960311672672) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 378852831658475540928)) (.node (.leaf (-371241794862286059680)) (.leaf 0))) (.node (.node (.leaf (-243947198134449019840)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 121096880321348624272) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-42646044783594808240)) (.leaf 0)) (.node (.leaf (-143430279303556161408)) (.leaf 0))) (.node (.node (.leaf 47466978489503322336) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-70258005094537882912)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 103231755517111809600) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))))

def specDual7West_c37 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 74519194268717543528) (.leaf 0)) (.node (.leaf (-349194135362738317768)) (.leaf 217551355380058887489))) (.node sdZero1 (.node (.leaf 0) (.leaf 42383764050203397728))))
            (.node (.node sdZero1 (.node (.leaf (-203236690666270427760)) (.leaf 45721100754465659104))) (.node (.node (.leaf 51446113914590011360) (.leaf (-317418543627371552424))) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 558603390661531241232)) sdZero1) (.node (.node (.leaf (-140806509306739550768)) (.leaf (-320491422194045948520))) (.node (.leaf 363688351180714438272) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf (-194081872535139806208))) (.node (.leaf (-41019421350960622216)) (.leaf 0))) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-7318080217884904248)) (.leaf 0)) (.node (.leaf 0) (.leaf (-11602196481713484872)))) (.node (.node (.leaf 77655985049993844912) (.leaf (-172209650077242277976))) (.node (.leaf 132127695789248550120) (.leaf 0))))
            (.node (.node (.node (.leaf 104768051660311086088) (.leaf 121470829715306072264)) sdZero1) (.node (.node (.leaf (-17620679366695965288)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 149337293222349216096) (.leaf (-227631976318099886312))) (.node (.leaf 92874676867287574888) (.leaf 0))) (.node (.node (.leaf 243530506424118306600) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-53762544369935526296)) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 26798500957062245008) (.leaf 315104089313493210175)) sdZero1) (.node (.node (.leaf (-209832227825516138720)) (.leaf (-177529531946109049328))) (.node (.leaf 21304514147639735472) (.leaf 0))))
            (.node (.node (.node (.leaf 88933502019932277240) (.leaf 285525670943588308704)) (.node (.leaf (-57440837179826181816)) (.leaf 0))) (.node (.node (.leaf (-127483859056144214144)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 151143794675998780552) (.leaf 91516097587109510720)) (.node (.leaf 464261394707584395808) (.leaf 0))) (.node (.node (.leaf 146609600914398701888) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-188260017689268345072)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-138608579305346308528)) (.leaf (-208583693809755856672))) (.node (.leaf 111588814498848126080) (.leaf 0))) (.node (.node (.leaf 172916059208207372160) (.leaf 0)) sdZero1))
            sdZero3)
          (.node
            (.node (.node (.node (.leaf (-113878943260865646360)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 91172000191567797432) (.leaf (-42034524931853512561))) (.node (.leaf 329542264893098783160) (.leaf 0))) (.node (.node (.leaf (-8348471496517780160)) (.leaf (-178165754612080593472))) sdZero1))
            (.node (.node (.node (.leaf 127828446993629909472) (.leaf 88012229382919690720)) (.node (.leaf 302140193883242997000) (.leaf 0))) (.node (.node (.leaf (-122080549283245859520)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 7766749814488955696) (.leaf 0)) (.node (.leaf (-86107908435475986624)) (.leaf 0))) (.node (.node (.leaf 35437121148861629408) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-46039911189165918752)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 103871139239739573616) (.leaf (-92574770362428194432))) (.node (.leaf (-10016998116502700448)) (.leaf 0))) (.node (.node (.leaf (-55742388167320609120)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 28245712837644398928) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 80936256325014206536) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-278992832994601010769))) (.node (.leaf (-88947511683354223816)) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-63274043175475625376)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-113923558634094788992)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-25762486382353353512)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

def specDual7West_c38 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-7122725164780670072)) (.leaf (-228460410970546713473))) (.node (.leaf 604660414569077085192) (.leaf 0))) (.node sdZero1 (.node (.leaf 0) (.leaf 85076726366517423392))))
            (.node (.node (.node (.leaf 125046353568248979784) (.leaf 0)) (.node (.leaf 0) (.leaf (-100092819505621053056)))) (.node (.node (.leaf 24405435605409417344) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-107235902949552057632)) (.leaf 0)) (.node (.leaf (-317909091504573772288)) (.leaf 0))) (.node (.node (.leaf 15020880583315090128) (.leaf (-327684439640404845696))) (.node (.leaf 140084508320745605984) (.leaf 0))))
            (.node (.node (.node (.leaf (-37256580630339050288)) (.leaf 0)) (.node (.leaf (-241382285447565624912)) (.leaf 0))) (.node (.node (.leaf (-88753657592614902592)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-245478360684360047376)) (.leaf 91966341405761674688)) sdZero1) (.node (.node (.leaf (-280522167764121925856)) (.leaf 242884153474855149888)) (.node (.leaf (-264243933487440988944)) (.leaf 0))))
            (.node (.node (.node (.leaf (-21101606489067073104)) (.leaf 14353419182149800416)) (.node (.leaf (-42439392664201178464)) (.leaf 0))) (.node (.node (.leaf (-84955656192224363328)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 77364806390546334048) (.leaf 54434946316077727168)) (.node (.leaf (-129057768736438530704)) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-51772634426664152928)) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 19069114137285089184) (.leaf 0)) (.node (.leaf 0) (.leaf (-928094438088340799207)))) (.node (.node (.leaf 268552666797608167888) (.leaf 752198987068539330520)) (.node (.leaf (-534036425704077084552)) (.leaf 0))))
            (.node (.node (.node (.leaf (-69135720835299356464)) (.leaf 407272081982825940800)) (.node (.leaf 476219895122543205664) (.leaf 0))) (.node (.node (.leaf (-446673184725943274048)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 3766311506326826640) (.leaf 0)) (.node (.leaf 219386700227046089392) (.leaf 0))) (.node (.node (.leaf 105009047436467664608) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-160043645305737782464)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 107581542326492631696) (.leaf 0)) (.node (.leaf 208988909078845232528) (.leaf 0))) (.node (.node (.leaf 38250676276128279040) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-123932690675932348192)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-12194223790500659776)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-1652170257070560944)) (.leaf 0)) (.node (.leaf 0) (.leaf 277733276639756041113))) (.node (.node (.leaf (-192644141274930763328)) (.leaf (-203296311740825079464))) (.node (.leaf 109835809872551126920) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf 17105738684506105344)) (.node (.leaf (-49229433888145226864)) (.leaf 0))) (.node (.node (.leaf (-63871203316609169024)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 70679302119940852944) (.leaf 0)) (.node (.leaf 160413565423367286544) (.leaf 0))) (.node (.node (.leaf (-37480991401178337536)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 25563671782326766464) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 275189480567900936704)) (.node (.leaf 135040607771263771856) (.leaf 0))) (.node (.node (.leaf (-157167190839578611616)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-31988686218423444352)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-17640028585637559904)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 103105623527298675968) (.leaf (-29733299293067912079))) (.node (.leaf 180038081585658703512) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-27510991377734900656)) (.leaf 0)) sdZero1) sdZero2))
          sdZero4)
        (.node
          (.node
            (.node (.node (.node (.leaf 12664290505458519632) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

def specDual7West_c39 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-591705705640784032)) (.leaf 13823927765227038834)) sdZero1) (.node (.node (.leaf 0) (.leaf 50097750596420351520)) sdZero1))
            (.node (.node (.node (.leaf 3949934441796495016) (.leaf 293775412607214620416)) (.node (.leaf (-27914942204457745328)) (.leaf 0))) (.node (.node (.leaf (-293384720565225271520)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 115247975843626481272) (.leaf (-204243774819277958496))) (.node (.leaf (-39256904007959403168)) (.leaf 0))) (.node (.node (.leaf 234713767340555494960) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-44312308113697602784)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 4855014905175451376) (.leaf 68205217742964916672)) sdZero1) (.node (.node (.leaf (-52663800725348168064)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 79001723038964244896) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 39822694017178120320) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 15351795515174371104)) (.node (.leaf (-162524043980753458592)) (.leaf 0))) (.node (.node (.leaf 24860426111217903712) (.leaf 0)) sdZero1))
            sdZero3)
          (.node
            (.node (.node (.node (.leaf 82643462807245353984) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 6902691292402454496) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 29456866044213250560) (.leaf (-228525467434342503424))) (.node (.leaf (-218086661835976722080)) (.leaf 0))) (.node (.node (.leaf 58235999840263206016) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-99362627533568726016)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 30017950006431236832) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 65310199146407225152) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 50528430882734648768) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)))

def specDual7West_c40 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-22837722606867122996)) (.leaf 0)) (.node (.leaf 0) (.leaf 187116258623476752424))) (.node sdZero1 (.node (.leaf 302040055205030083560) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf (-492582282715501220076))) sdZero1) (.node (.node (.leaf (-92632293985905294146)) (.leaf 254074220205866601112)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-30877285740602671152)) (.leaf 0)) (.node (.leaf (-102413397861766665312)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-354137611797616019486))) (.node (.leaf 59171404690834929994) (.leaf 0))))
            (.node (.node (.node (.leaf 158645228278262811612) (.leaf 0)) (.node (.leaf 0) (.leaf (-189590927294692207780)))) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-155477416297474644400)) (.leaf 76706101424105026191)) sdZero1) (.node sdZero1 (.node (.leaf 193363722282214387696) (.leaf 205911130158339849458))))
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf 375623089960702459937))) (.node (.node (.leaf (-78075801727757798340)) (.leaf 0)) (.node (.leaf 155733837395523346226) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-79097711764787257536)) (.leaf 148451877468906506763)) sdZero1) (.node (.node (.leaf 0) (.leaf (-13800174423543580314))) (.node (.leaf 123313312793559062086) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf (-9573278510933049033))) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 36521322706374700128) (.leaf 0)) sdZero1) sdZero2)
            (.node (.node sdZero1 (.node (.leaf (-149470112207473183904)) (.leaf 350011850599343290480))) (.node (.node (.leaf 52843159959799790640) (.leaf 0)) (.node (.leaf 255274738687009843712) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-129870548779551929328)) (.leaf 250661451333555429928)) (.node (.leaf 63261244250930737424) (.leaf 0))) (.node (.node (.leaf (-188924806430676269840)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 49780835261542130360) (.leaf 8799966814414074352)) (.node (.leaf (-299836234354347073184)) (.leaf 0))) (.node (.node (.leaf 191927271665885364216) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-65166878831236182576)) (.leaf 0)) (.node (.leaf 0) (.leaf 350714678693160085184))) (.node (.node (.leaf (-800405274181504904)) (.leaf 60996303605361423864)) sdZero1))
            (.node (.node (.node (.leaf (-35963060662733933192)) (.leaf (-74392479679986993576))) (.node (.leaf 195813083378891938944) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-163051970729271711656))) (.node (.leaf (-238707299035031368160)) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf 13258208704298749744) (.leaf 0)) sdZero1) sdZero2)))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 59079710317473414780) (.leaf 0)) (.node (.leaf 463015510148364331804) (.leaf 18652484181512629108))) (.node sdZero1 (.node (.leaf (-273428485128466216032)) (.leaf 0))))
            (.node (.node (.node (.leaf (-73219099365624142744)) (.leaf 48712685889731512600)) (.node (.leaf (-176216212519868251128)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 64596721739473832016)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 96007619178232993360) (.leaf 45042728494026183192)) (.node (.leaf 228133501466263468128) (.leaf 0))) (.node (.node (.leaf (-174385634844736349200)) (.leaf 0)) (.node (.leaf (-235743492056328056880)) (.leaf 0))))
            (.node (.node (.node (.leaf 159552950550816213632) (.leaf (-137816108144562640928))) (.node (.leaf 46735800472693313088) (.leaf 0))) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 80212514984352853848) (.leaf 0)) (.node (.leaf (-90503803580746102168)) (.leaf (-101270079203619972600)))) (.node (.node (.leaf 0) (.leaf 41229724207248080856)) sdZero1))
            (.node (.node (.node (.leaf (-13521609956387688912)) (.leaf 111784997530823894912)) (.node (.leaf (-122680195373548280640)) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-9711632697605254704)) (.leaf 189231635820644938976)) (.node (.leaf 47590313192778827736) (.leaf 0))) (.node (.node (.leaf (-129255874133838844688)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-41483982740184405400)) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-42463840879913618472)) (.leaf (-66470837147953603776))) (.node (.leaf 58283293517625726808) (.leaf 0))) (.node (.node (.leaf (-28399360188435179344)) (.leaf 0)) (.node (.leaf (-65260223554840927672)) (.leaf 0))))
            (.node (.node (.node (.leaf (-249514142299339703520)) (.leaf (-5378097021884176192))) (.node (.leaf (-224236630316670679048)) (.leaf 0))) (.node (.node (.leaf 8148458209498374560) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-22756820681881679072))) (.node (.leaf (-192114575373492869880)) (.leaf 0))) (.node (.node (.leaf (-58245328795034062784)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 48434668305963765896) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 126340722901209635880) (.leaf (-220714005312595383296))) (.node (.leaf 24482854225258928936) (.leaf 0))) (.node (.node (.leaf 53058638969393523808) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-88720898917925287952)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 44111425990874802208) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))))

def specDual7West_c41 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 71572082393221511948) (.leaf 0)) (.node (.leaf (-594222635336908652976)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-520356069532432901788))) (.node (.leaf 160852770167390211316) (.leaf 0))))
            (.node (.node (.node (.leaf (-96627343930711825552)) (.leaf 270957844093748053608)) (.node (.leaf (-632310460786195528440)) (.leaf 0))) (.node (.node (.leaf 262820312192406292880) (.leaf 0)) (.node (.leaf (-45570258821488704216)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-145402130492582801800)) (.leaf (-111010935442566322968))) sdZero1) (.node (.node (.leaf 0) (.leaf 221564279298704249536)) (.node (.leaf (-260821189341415693424)) (.leaf 0))))
            (.node (.node (.node (.leaf 1346257766120859904) (.leaf 19002508361173050576)) sdZero1) (.node (.node (.leaf (-106763730911081129104)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-159667153967448304552)) (.leaf 0)) (.node (.leaf 0) (.leaf (-735890427050058530848)))) (.node (.node (.leaf 100164163253956251408) (.leaf 399419584849311607792)) sdZero1))
            (.node (.node (.node (.leaf (-136846735611643022536)) (.leaf 207943830131998796264)) (.node (.leaf (-7231772524842862208)) (.leaf 0))) (.node (.node (.leaf (-297114212296595735624)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 9135885898619649600) (.leaf 375902067633509843448)) (.node (.leaf 111366143104854699816) (.leaf 0))) (.node (.node (.leaf (-156760775527777844536)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-95837584361300811032)) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 185978266320297444288) (.leaf 0)) (.node (.leaf 542780669180116042808) (.leaf 0))) (.node (.node (.leaf (-226699246472776975456)) (.leaf 617101944503436611552)) (.node (.leaf (-843076145260477802688)) (.leaf 0))))
            (.node (.node (.node (.leaf (-57237040806618746952)) (.leaf 150446162696956867200)) (.node (.leaf 241458012300363358312) (.leaf 0))) (.node (.node (.leaf (-256447694880663905056)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 137270490547516988192) (.leaf (-213296845883212517824))) (.node (.leaf 333948373865439202432) (.leaf 0))) (.node (.node (.leaf 129234647435419542240) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-211223124937099530816)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 46339800358745866928) (.leaf (-898801255911599604640))) (.node (.leaf 528439516129612186912) (.leaf 0))) (.node (.node (.leaf 286296338290839620800) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-68217360990292950528)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-41742602381487772400)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 8030828289139370716) (.leaf 146496366219094105428)) (.node (.leaf (-107037299344211980908)) (.leaf 0))) (.node (.node (.leaf (-24141238903185633536)) (.leaf 0)) (.node (.leaf 56387473797965326464) (.leaf 0))))
            (.node (.node (.node (.leaf (-90611089244732761640)) (.leaf (-87262677828712147904))) (.node (.leaf 62319331018414406952) (.leaf 0))) (.node (.node (.leaf 36801684558421795360) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-61972019012485823272)) (.leaf 224672565787258155936)) (.node (.leaf (-27947853979789599168)) (.leaf 0))) (.node (.node (.leaf (-100458132218469063872)) (.leaf 0)) sdZero1))
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-6359812175211155576)) (.leaf 266524048802670399616)) (.node (.leaf 38195458552299824992) (.leaf 0))) (.node (.node (.leaf (-129408149624352018784)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 75358540630147852464) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 44771714864611591264) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-68670356599678882768)) (.leaf 399213934905106684576)) (.node (.leaf (-15111220219584451632)) (.leaf 0))) (.node (.node (.leaf (-104485278212269232064)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 48775395899102747808) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-67952823043039165120)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 42861407898125405928) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

def specDual7West_c42 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-19632850266922807768)) (.leaf 0)) (.node (.leaf (-189516808303287866040)) (.leaf 0))) (.node (.node (.leaf (-168315434510172522832)) (.leaf (-83863254015357011076))) (.node (.leaf 131560062463682955220) (.leaf 0))))
            (.node (.node (.node (.leaf (-224413132602290800880)) (.leaf 0)) (.node (.leaf (-33396087796620202992)) (.leaf (-84632885665585350816)))) (.node (.node (.leaf 110013498438914051632) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf (-110479850922925752392)))) (.node (.node (.leaf 0) (.leaf 258146414142742433336)) sdZero1))
            (.node (.node (.node (.leaf 68264433646901193272) (.leaf 35959609059293788576)) (.node (.leaf 188521261443594123608) (.leaf 0))) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-164206895979996554704)) (.leaf 72773002843571042536)) sdZero1) (.node (.node (.leaf 0) (.leaf 152599907200905726864)) sdZero1))
            (.node (.node (.node (.leaf (-159172266225819536544)) (.leaf 0)) (.node (.leaf (-192682736258347411088)) (.leaf 0))) (.node (.node (.leaf (-7528906853719812912)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-139928069489015196088)) (.leaf 180061112801624714368)) (.node (.leaf (-536318412319645151216)) (.leaf 0))) (.node (.node (.leaf (-181253438422190616864)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 139650655174167145088) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 33311269768507014672) (.leaf 0)) (.node (.leaf 182473738385251166376) (.leaf 482041798759587487520))) (.node (.node (.leaf (-85086321616820534160)) (.leaf 10804561529277863200)) sdZero1))
            (.node (.node (.node (.leaf 0) (.leaf (-335388699919997565824))) sdZero1) (.node (.node (.leaf 182842379796895123696) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-127751141520131745512)) (.leaf (-78254398658560335744))) sdZero1) (.node (.node (.leaf (-100456709251868998096)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 40612550173706202480) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 35602517728316987304) (.leaf 0)) (.node (.leaf 235865412171117110080) (.leaf 0))) (.node (.node (.leaf (-61381218777434226320)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-167775882639021021904)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-14967786221990531912)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 100209481612959282308) (.leaf 0)) sdZero1) (.node (.node (.leaf (-211596286012377161728)) (.leaf (-95278998985746531884))) (.node (.leaf (-141020104462058161380)) (.leaf 0))))
            (.node (.node (.node (.leaf (-136873601040267993296)) (.leaf 48365111842024991456)) (.node (.leaf (-75695505724748516488)) (.leaf 0))) (.node (.node (.leaf 7855099693612538608) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-103672801243849828072)) (.leaf 176755350050302197760)) (.node (.leaf 244459351029736577344) (.leaf 0))) (.node (.node (.leaf (-127034600109923146416)) (.leaf 0)) sdZero1))
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 11976806829173646496) (.leaf (-119758630137406260880))) (.node (.leaf 195810589381401503872) (.leaf 0))) (.node (.node (.leaf 75872782017956946480) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 29842441574338851952) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-34829300257628098024)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 21304546139212624296) (.leaf 46225831918785628624)) (.node (.leaf 415736939833799810688) (.leaf 0))) (.node (.node (.leaf 8172479060843417664) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 49383072504158919792) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-50159818672594932752)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 32465719952712796280) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

def specDual7West_c43 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 46121000468779751716) (.leaf (-4013261479003366060))) (.node (.leaf 314241799986464831932) (.leaf 0))) (.node (.node (.leaf (-110766169555879793128)) (.leaf (-63826254264402572704))) sdZero1))
            (.node (.node sdZero1 (.node (.leaf (-331124384352344810392)) (.leaf 0))) (.node (.node (.leaf (-19043942810519747120)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-170165089498478733120))) (.node (.leaf (-129784879250912674472)) (.leaf 0))) (.node (.node (.leaf 14175377354118602136) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 24175075116590976744) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-50498076675834405952))) (.node (.leaf (-288608882380760945080)) (.leaf 0))) (.node (.node (.leaf (-46631191082760412144)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-152331362608792773408)) (.leaf 0)) sdZero1) sdZero2))
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-22517390570861629448)) (.leaf (-225344931361600784768))) (.node (.leaf (-153513663062421889584)) (.leaf 0))) (.node (.node (.leaf 121606266913774412272) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-44858250603535347920)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-57004167256007657168)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 70990309103244254984) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-20994771815800206308)) (.leaf (-315006721680413795084))) (.node (.leaf (-378285351958055256124)) (.leaf 0))) (.node (.node (.leaf 46428576941141842048) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-126188545800384951752)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-33555872082692037104)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-2308946272130754240)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-93796784481486447760)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)))

def specDual7West_c44 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-29155612900736428308)) (.leaf 0)) sdZero1) (.node (.node (.leaf 0) (.leaf (-497454484751204779574))) sdZero1))
            (.node (.node (.node (.leaf 0) (.leaf 226354390493646266946)) sdZero1) (.node (.node (.leaf 0) (.leaf 246728630451710793512)) (.node (.leaf (-91219519644538196134)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 332954801673548996418)) sdZero1) (.node (.node (.leaf 0) (.leaf (-126648732263679421028))) (.node (.leaf 274998919569290986078) (.leaf 0))))
            (.node (.node (.node (.leaf (-97271518521886098908)) (.leaf (-232279713168739049346))) sdZero1) (.node (.node (.leaf (-816312099840944978)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 108230652096606791220)) sdZero1) (.node (.node (.leaf 35319075283741150974) (.leaf (-106469510434089746980))) (.node (.leaf 243633117273335571178) (.leaf 0))))
            (.node (.node (.node (.leaf 42466434527822931704) (.leaf 0)) sdZero1) (.node (.node (.leaf (-856456094708768176)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node sdZero1 (.node (.leaf (-21583696511427072472)) (.leaf 0))) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf (-136883653698479063920)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 75053130599744980096)) (.node (.leaf (-154689292625865748432)) (.leaf 0))))
            (.node (.node (.node (.leaf 37626938997158085976) (.leaf 211710843484032181432)) (.node (.leaf (-143201095924086327480)) (.leaf 0))) (.node (.node (.leaf (-26754413588026755832)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-40476102491902308192)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-20884061662874102592)) (.leaf 33071296516938761880)) (.node (.leaf (-124404367077294829600)) (.leaf 0))) (.node (.node (.leaf 147230543084579911736) (.leaf 0)) sdZero1))
            sdZero3)
          sdZero4)))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 74479882786004152184) (.leaf 376447884424968232960)) sdZero1) (.node (.node (.leaf 0) (.leaf 81186957629615632224)) sdZero1))
            (.node (.node (.node (.leaf 184818962548785697224) (.leaf (-156131231743829222040))) (.node (.leaf 177202118801407346512) (.leaf 0))) (.node (.node (.leaf 195722105160571623184) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-240360506183255637040)) (.leaf 133138899503819769608)) (.node (.leaf (-77290744155823989112)) (.leaf 0))) (.node (.node (.leaf (-252369766261378901128)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-264288860809914928968)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 188446065649709260296) (.leaf 74563902519636382528)) (.node (.leaf 351760999328914564576) (.leaf 0))) (.node (.node (.leaf 19333429455776996856) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-100364467884812745552)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 269560662323439126440) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-127966162143531241688)) (.leaf 340113498599511252560)) (.node (.leaf 146476380005091307936) (.leaf 0))) (.node (.node (.leaf (-179259986006589443920)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-39430216546470763552)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 95659012064450566032) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-68399419225418676200)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

def specDual7West_c45 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf 231978404252903465992))) (.node (.node (.leaf 0) (.leaf 109230132658394825272)) (.node (.leaf (-96952132679129884472)) (.leaf 0))))
            (.node (.node (.node (.leaf 172558019946799005168) (.leaf 30194709387411144896)) (.node (.leaf (-85386423398285441312)) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf 1729129848354621984) (.leaf (-91239506952608226560))) (.node (.leaf 202405668075591691104) (.leaf 0))) (.node (.node (.leaf 36172934318195314736) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 20566479584535736544) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-132590666969875121888))) (.node (.leaf 73041433419509336688) (.leaf 0))) (.node (.node (.leaf (-8118822785450683136)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 52372280592719231776) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 37661630569564235600) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 25853311482698151672) (.leaf 0)) (.node (.leaf 151440523701246492704) (.leaf 0))) (.node (.node (.leaf (-70396008458833249568)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 2216799417748645104) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 37049818962027778992) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-30766338510145047792)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-5118991849358185536)) (.leaf 0)) (.node (.leaf 211739110943160472376) (.leaf 0))) (.node (.node (.leaf 73440998503048490752) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 123332964214171548712) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-18268100162159019752)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 3967292139518085056) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 27567224063544271752) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)))

def specDual7West_c46 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-78639349093127964332)) (.leaf 0)) (.node (.leaf 0) (.leaf 2997345433796038080))) (.node (.node (.leaf 54767515788935445344) (.leaf 107858338547667211560)) (.node (.leaf 176327874895835685376) (.leaf 0))))
            (.node (.node (.node (.leaf (-84261195520634840120)) (.leaf (-67393556432588855984))) (.node (.leaf (-112974114409854968600)) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-115770321414155595736)) (.leaf 261332116372449659488)) (.node (.leaf 25668292473446952240) (.leaf 0))) (.node (.node (.leaf (-281665902398814299648)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 96164119247043491816) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 52861523550443483784) (.leaf 84423760814783773064)) (.node (.leaf 117892139553243295640) (.leaf 0))) (.node (.node (.leaf 18708420881922249952) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 8852551099425067360) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 15377713888917296872) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-30138447954445168248)) (.leaf 161654654136212829040)) (.node (.leaf (-20581302872902393528)) (.leaf 0))) (.node (.node (.leaf (-100688201350625366752)) (.leaf 0)) sdZero1))
            sdZero3)
          (.node
            (.node (.node (.node (.leaf (-8113290236036882208)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-48987009213079090560)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 125309504678161534432)) (.node (.leaf 74922850698186781392) (.leaf 0))) (.node (.node (.leaf (-81504024062095746304)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-106894172826546330176)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-12998579608583574704)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-3897151170350162432)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 16108119749307182576) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)))

def specDual7West_c47 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            sdZero3
            (.node (.node (.node (.leaf (-39229180752094184280)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-4161960157592678024)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 21324731373725310256) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 34358311168580874816) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-15710149966163298992)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)
      sdZero6))

def specDual7West_c48 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 11625330242327196616) (.leaf 235966500977659423980)) sdZero1) (.node (.node (.leaf (-456313459810136633306)) (.leaf (-508689856479705842476))) (.node (.leaf (-112640014882710606252)) (.leaf 0))))
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf (-355299611319927734134)))) (.node (.node (.leaf 0) (.leaf 624371440104875046744)) sdZero1)))
          (.node
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf (-187077658380739052280)))) (.node (.node (.leaf 157954623819199976718) (.leaf 0)) (.node (.leaf 117327159065910579730) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf (-129517221214652202612))) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-21574267710448157840)) (.leaf 0)) sdZero1) (.node (.node (.leaf 73210361528899073675) (.leaf 200144557547777309862)) (.node (.leaf 392559720618786136943) (.leaf 0))))
            (.node (.node sdZero1 (.node (.leaf 387449665453468420239) (.leaf (-174688138926612239844)))) (.node (.node (.leaf (-60484752928184938041)) (.leaf (-94934793051493692238))) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 7944982225475984896) (.leaf 0)) sdZero1) (.node (.node (.leaf (-29845120772581369447)) (.leaf 172689751984479132338)) (.node (.leaf 320091301249255922957) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf 258696961063129602076)) (.node (.leaf (-262877107486168893713)) (.leaf 0))) (.node (.node (.leaf (-99150108750811768481)) (.leaf 0)) sdZero1)))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 13728064727147299432) (.leaf 0)) (.node (.leaf 151608524456941789824) (.leaf (-76310026433598494640)))) (.node (.node (.leaf 318720457088782693616) (.leaf 0)) (.node (.leaf 0) (.leaf 230161923008775663968))))
            (.node (.node sdZero1 (.node (.leaf 142010988791698926704) (.leaf 0))) (.node (.node (.leaf 118622373215960560720) (.leaf 217153270634058190000)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-163616120440413967920)) (.leaf 0)) (.node (.leaf (-280985486527295471488)) (.leaf (-352711693292329014864)))) (.node (.node (.leaf 0) (.leaf 22632181502374114080)) sdZero1))
            (.node (.node (.node (.leaf 21662607338910288896) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-45788148056938532896))) sdZero1) (.node (.node (.leaf 90541505896207421048) (.leaf 155688284882106739824)) (.node (.leaf (-317841889138393719200)) (.leaf 0))))
            (.node (.node (.node (.leaf 19832678165037934208) (.leaf 0)) (.node (.leaf 232165091590959432128) (.leaf 0))) (.node (.node (.leaf 81728325932183163072) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 5447864768481317392) (.leaf 0)) (.node (.leaf (-408662843176558798960)) (.leaf 0))) (.node (.node (.leaf (-79740670431251481120)) (.leaf 0)) sdZero1))
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-310762981926436482656))) (.node (.leaf (-63809804746103218088)) (.leaf 0))) (.node sdZero1 (.node (.leaf (-303193298864125556256)) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf 393015600436759987192)) (.node (.leaf (-65377169538989005752)) (.leaf 0))) (.node (.node (.leaf 40754446327757712328) (.leaf 0)) (.node (.leaf (-21823635891423630528)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf (-43683532190970770216)) (.leaf 0)) (.node (.leaf 0) (.leaf 635651701459994925304))) (.node (.node (.leaf (-225079182376047862384)) (.leaf (-608411554194110045824))) (.node (.leaf 153587983531217652688) (.leaf 0))))
            (.node (.node (.node (.leaf (-130844498178229995872)) (.leaf 206727047303259427296)) (.node (.leaf (-223418117286436063696)) (.leaf 0))) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 131610559246560286688) (.leaf 0)) (.node (.leaf 31502272003458069088) (.leaf 163140965496955806224))) (.node (.node (.leaf 0) (.leaf 46557884002440446880)) sdZero1))
            (.node (.node (.node (.leaf 0) (.leaf 299754827925050643064)) (.node (.leaf (-207317817619542927632)) (.leaf 0))) (.node (.node (.leaf 10314546757768315240) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 26466222414783091072) (.leaf 540428148859057227272)) (.node (.leaf 518920509097291102120) (.leaf 0))) (.node (.node (.leaf (-159787205952385915720)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-115921027012113193544)) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 13571531809381292160) (.leaf 465300360789941389760)) (.node (.leaf 239059447473144977208) (.leaf 0))) (.node (.node (.leaf 314631566908700501336) (.leaf 0)) (.node (.leaf 150327622071623182016) (.leaf 0))))
            (.node (.node (.node (.leaf (-397774270746358547536)) (.leaf 285520002653083232096)) (.node (.leaf 96108006228510392576) (.leaf 0))) (.node (.node (.leaf (-285818938695550548672)) (.leaf 0)) sdZero1)))
          (.node
            sdZero3
            (.node (.node (.node (.leaf 131295898663099293792) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-704024553281402139072))) (.node (.leaf 64971453198912014720) (.leaf 0))) (.node (.node (.leaf 300959720824178625792) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 111240037480336741984) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-20901475426957542784)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))))

def specDual7West_c49 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 256190060118247926568) (.leaf 0)) sdZero1) (.node (.node (.leaf 52480916565002905224) (.leaf 0)) (.node (.leaf 229351138989900259976) (.leaf (-323030870113286611856)))))
            (.node (.node (.node (.leaf (-532658799437519523424)) (.leaf 0)) sdZero1) (.node (.node (.leaf 107523440301384153496) (.leaf 9243924205453007424)) (.node (.leaf (-153984217323025352424)) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 81125858136883850352) (.leaf 0)) (.node (.leaf 485838769663575284176) (.leaf 0))) (.node (.node (.leaf (-163018325482065248400)) (.leaf 322561581449031304080)) (.node (.leaf (-469417845352130803600)) (.leaf 0))))
            (.node (.node (.node (.leaf 115883424423466016960) (.leaf 33232761873012072640)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-71568041701922932104)) (.leaf 0)) (.node (.leaf 0) (.leaf (-664114353876636122800)))) (.node (.node (.leaf 0) (.leaf 198309899789725461664)) (.node (.leaf (-397890586571227903760)) (.leaf 0))))
            (.node (.node (.node (.leaf 502232103905630252832) (.leaf 129742336654317603552)) (.node (.leaf 733681191518064849472) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-282729990950654491104)) (.leaf (-260221540976170758720))) (.node (.leaf (-229400285334260952976)) (.leaf 0))) (.node (.node (.leaf 179476986004907487616) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-155597815923979413472)) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 72170812314872236432) (.leaf 0)) (.node (.leaf 0) (.leaf 561790614226535546088))) (.node (.node (.leaf (-260063343499180978704)) (.leaf 230566716455328445560)) (.node (.leaf (-56293850902352712344)) (.leaf 0))))
            (.node (.node (.node (.leaf (-32969125758324817576)) (.leaf 139518619204236539712)) (.node (.leaf (-158160621718930637624)) (.leaf 0))) (.node (.node (.leaf (-41235578646094754912)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 164042191094307445728) (.leaf 100263143915482834208)) sdZero1) (.node (.node (.leaf 80342206607622497696) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 32911935119145757696) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-232109213557364920920)) (.leaf 94979927085854636256)) (.node (.leaf (-21157304600346012480)) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-36753919436565242976)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-89695086844886920368)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 177114133464214297968) (.leaf 0)) (.node (.leaf 0) (.leaf 71580685627931838072))) (.node (.node (.leaf 0) (.leaf (-44448171041626352344))) (.node (.leaf 117832869951881939480) (.leaf 0))))
            (.node (.node (.node (.leaf 204780709168845043448) (.leaf 191061161634027032064)) (.node (.leaf 395837435886344127464) (.leaf 0))) (.node (.node (.leaf (-216096895346759020576)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 217123055174272421200) (.leaf (-84435623758879028832))) (.node (.leaf 244848351629233288896) (.leaf 0))) (.node (.node (.leaf 94207645795160233920) (.leaf 0)) sdZero1))
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 33262165757140145800) (.leaf 24808418039948763392)) (.node (.leaf 114455864692715545408) (.leaf 0))) (.node (.node (.leaf (-140099081481089512352)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 205850005831385252816) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 130642222737888145632) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-49556946225268533688)) (.leaf 3022511182517623712)) (.node (.leaf (-57134712174673671664)) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-96749683785077950752)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-136240652373829672576)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-21252637552098271544)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

def specDual7West_c50 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 159707253273398109316) (.leaf 0)) (.node (.leaf 395185420986624424640) (.leaf 0))) (.node sdZero1 (.node (.leaf (-100001459948630563304)) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf (-50554519077307088304))) (.node (.leaf 101048750965592113848) (.leaf 0))) (.node (.node (.leaf 164065017684570424192) (.leaf 274481022754168587104)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 267083808311734292448) (.leaf 0)) (.node (.leaf 0) (.leaf 63193994388037417312))) (.node (.node (.leaf 183457691309216809616) (.leaf (-218752317878553110016))) (.node (.leaf 110702284820538388928) (.leaf 0))))
            (.node (.node (.node (.leaf 59537865836310381688) (.leaf 88753657592614902592)) (.node (.leaf 144947777566434148784) (.leaf 0))) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 63987209064026211592) (.leaf (-205383803320441174200))) (.node (.leaf (-24717522718125626488)) (.leaf 0))) (.node (.node (.leaf 21365638061843768336) (.leaf (-270304753513839379760))) sdZero1))
            (.node (.node (.node (.leaf 200946346750254714176) (.leaf (-64212261299719582480))) (.node (.leaf (-15821045643474860096)) (.leaf 0))) (.node (.node (.leaf 104286149140727134256) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-136581304511692606184)) (.leaf 5167426249641815536)) sdZero1) (.node (.node (.leaf (-69317122116404510320)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 64975977647803215408) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 75345215025359539640) (.leaf 0)) (.node (.leaf 303507706681247272536) (.leaf 149664994786519826352))) (.node (.node (.leaf (-174183635897882716704)) (.leaf 0)) (.node (.leaf (-50805837780870434320)) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf 39401102743117333248)) (.node (.leaf (-328868950050422660960)) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf 220063985826087044272) (.leaf 0)) (.node (.leaf 91460566079283594512) (.leaf 0))) (.node (.node (.leaf 57522752935650664160) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 152455945140653153664) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-123997971727015204464)) (.leaf 0)) (.node (.leaf (-235069218004086546576)) (.leaf 0))) (.node (.node (.leaf (-58226774181737480640)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 136115576850261248800) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 7280810248783069760) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 46604129770806898840) (.leaf (-167893357441849069848))) (.node (.leaf (-101348637461721519848)) (.leaf 0))) (.node (.node (.leaf 29618098844942543936) (.leaf 0)) (.node (.leaf (-174978438543809468448)) (.leaf 0))))
            (.node (.node (.node (.leaf 126626969898796647824) (.leaf (-98095492583449211840))) (.node (.leaf 73163774493747737520) (.leaf 0))) (.node (.node (.leaf 13219760597466276608) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-25934037088003230656)) (.leaf 0)) (.node (.leaf 64424617157154455088) (.leaf 0))) (.node (.node (.leaf (-44133610659632037440)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 42100335437986962944) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 51879699199793711232) (.leaf (-52450139628163686336))) (.node (.leaf 126225602156010671504) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf 2453569944072708608) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 128985033380084684096) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-44340060929001924832)) (.leaf 0)) sdZero1) (.node (.node (.leaf (-22935097931235070592)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 9980520640210423376) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-71305801729175449664)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-38757669888858080944)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

def specDual7West_c51 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 62925955903170837224) (.leaf 152424666650996536952)) (.node (.leaf 120402813756400203448) (.leaf 0))) (.node (.node (.leaf (-332411208740034988848)) (.leaf 0)) (.node (.leaf (-235125412251591328416)) (.leaf 0))))
            (.node (.node (.node (.leaf 228833759065912660960) (.leaf 183480372200991682112)) (.node (.leaf 452384200891226489520) (.leaf 0))) (.node (.node (.leaf (-122814365904847008736)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-31811433673405123696)) (.leaf 223673273920647893728)) (.node (.leaf 203022105849593378400) (.leaf 0))) (.node (.node (.leaf (-51659270258588698224)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-66094804652006031968)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 86444615817624930144) (.leaf (-68205217742964916672))) (.node (.leaf 3625031156049367488) (.leaf 0))) (.node (.node (.leaf 72639898630957369664) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-68729331444101198944)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 10001275062923362816) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 24600400296044032096)) (.node (.leaf (-680858862740702880)) (.leaf 0))) (.node (.node (.leaf 16220174321306916960) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-29204036093320744384)) (.leaf 0)) sdZero1) sdZero2))
          sdZero4)
        sdZero5))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 12994730700816398984) (.leaf 90764675547403155688)) (.node (.leaf (-258820895151761078504)) (.leaf 0))) (.node (.node (.leaf 124095975458642071520) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-67935900683293634864)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-20507060573181034176)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 14785188566794954144) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 39077846263717733184) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)))

def specDual7West_c52 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-36521691143806952188)) (.leaf 0)) (.node (.leaf 0) (.leaf (-222650572900074554096)))) (.node (.node (.leaf (-80020499572958857976)) (.leaf 0)) (.node (.leaf (-260549209909902228888)) (.leaf 105869386976607200600))))
            (.node (.node (.node (.leaf 199273924533458974824) (.leaf 0)) (.node (.leaf 398881162410869703936) (.leaf 63759573285915491376))) (.node sdZero1 (.node (.leaf 62463155228645645504) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 228551399256170342608) (.leaf 579993934400076147408)) sdZero1) (.node (.node (.leaf (-14745776472099612232)) (.leaf (-403840133036350257168))) (.node (.leaf 137488653521695349096) (.leaf 0))))
            (.node (.node sdZero1 (.node (.leaf (-82615774487644775896)) (.leaf 0))) (.node (.node (.leaf 256309520671464471680) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 62592509915045929416) (.leaf (-321343450850304202688))) sdZero1) (.node (.node (.leaf 79512349593633573104) (.leaf 194077497919947002008)) (.node (.leaf (-276751474404900049816)) (.leaf 0))))
            (.node (.node (.node (.leaf 208292252252392107728) (.leaf 58100076045567850816)) (.node (.leaf 481187260989884260928) (.leaf 0))) (.node (.node (.leaf (-16951552008137569536)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-115103026739896196888)) (.leaf (-246427781743428606208))) (.node (.leaf 166354096200353264064) (.leaf 0))) (.node (.node (.leaf 167056413164595225344) (.leaf 0)) sdZero1))
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 67273980099250323656) (.leaf (-175773588659391686448))) (.node (.leaf 42488834540761222936) (.leaf 0))) (.node (.node (.leaf 309181219927654876672) (.leaf 0)) (.node (.leaf 152375777214921347296) (.leaf 0))))
            (.node (.node (.node (.leaf 0) (.leaf 109333092339830860256)) (.node (.leaf (-74102141205083949344)) (.leaf 0))) (.node (.node (.leaf (-31059741414770985376)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 178324845856740941472)) (.node (.leaf (-128289542280845799296)) (.leaf 0))) (.node (.node (.leaf (-90637024237481146464)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 147077570705666904032) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-17198535617368030160)) (.leaf 4621132888420561536)) (.node (.leaf (-255857259473734572192)) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf 86163014626937486208) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-16257773373656690848)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 26507349994533148000) (.leaf 0)) (.node (.leaf (-149426447011199532176)) (.leaf (-319145551103646609024)))) (.node (.node (.leaf 183733445046291833120) (.leaf 26231313024713668352)) sdZero1))
            (.node (.node (.node (.leaf (-60431259820857014448)) (.leaf 71095212310868650464)) (.node (.leaf (-23786861678282873312)) (.leaf 0))) (.node (.node (.leaf (-55386545580982669536)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-64123517087625913376)) (.leaf (-123958493934468546144))) sdZero1) (.node (.node (.leaf 115477302044644921600) (.leaf 0)) sdZero1))
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-1246581021936508784)) (.leaf (-176557789133054099968))) (.node (.leaf (-122268992352751303776)) (.leaf 0))) (.node (.node (.leaf 79797702676703425440) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 18111744383260184384) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-93259495750691410432)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-37121438589661277504)) (.leaf (-233831415871150522656))) sdZero1) (.node (.node (.leaf 168488662874571809984) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 6016308169903665824) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-42542384091216534336)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-9880066192971929776)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

def specDual7West_c53 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 55386571927423887336) (.leaf 0)) (.node (.leaf 0) (.leaf (-226303957222951896272)))) (.node (.node (.leaf 20534511223890238288) (.leaf (-17743550767838249728))) (.node (.leaf 816610765484101408) (.leaf 0))))
            (.node (.node (.node (.leaf (-127707395294059422080)) (.leaf 0)) (.node (.leaf (-166171788674769516160)) (.leaf 0))) (.node (.node (.leaf 85717147738378260800) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-127780791773673106976)) (.leaf 102782301278038408800)) (.node (.leaf 2453200591823249568) (.leaf 0))) (.node (.node (.leaf (-37039922560390461792)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 82582479188664167456) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 111905844889996620672)) (.node (.leaf 2359110904183499264) (.leaf 0))) (.node (.node (.leaf (-32899171314875120448)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 12010167296864306240) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-47405489289088055168)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 158013347150243000448)) (.node (.leaf 49180023241754622624) (.leaf 0))) (.node (.node (.leaf (-20439432976046388896)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 53231498372850375872) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 139669563465920768) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-27925266876539175744)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 37646872680247439168) (.leaf 0)) sdZero1) (.node (.node (.leaf 67733272656851728544) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-60683462575788303280)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-20486215745355021520)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 33694015046866460992) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-3022437371672259264)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)))

def specDual7West_c54 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 13620896061285694100) (.leaf 444015921494201036752)) sdZero1) (.node (.node (.leaf 0) (.leaf (-207332940192936135208))) sdZero1))
            (.node (.node (.node (.leaf 0) (.leaf (-100369262262814553904))) (.node (.leaf (-651804145564834794072)) (.leaf 0))) (.node (.node (.leaf 180460620190796760224) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node sdZero1 (.node (.leaf (-87843633697599722448)) (.leaf 0))) (.node (.node (.leaf 18483963155185474272) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 47676024164341894872) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 102897793959997454456) (.leaf (-189297641983084168936))) (.node (.leaf (-4965379731502618968)) (.leaf 0))) (.node (.node (.leaf 31119249134967220976) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-67357429191797765968)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-26024050228271013048)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 26316431982175158296) (.leaf (-92376578571598739920))) (.node (.leaf 40886323010327065304) (.leaf 0))) (.node (.node (.leaf 9117610590304054560) (.leaf 0)) sdZero1))
            sdZero3)
          (.node
            (.node (.node (.node (.leaf 23072827354951013120) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        sdZero5))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 10950517601595554976) (.leaf (-99296620587181249248))) (.node (.leaf (-76278818959650149136)) (.leaf 0))) (.node (.node (.leaf 29858214739834312960) (.leaf 0)) sdZero1))
            sdZero3)
          (.node
            (.node (.node (.node (.leaf 26235623824341640208) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        sdZero5)
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-67900844536699222064)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)))

def specDual7West_c55 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 51056362848285678712) (.leaf (-73265881684888933744))) sdZero1) (.node (.node (.leaf (-60396421465525247600)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-57661378665100489008)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 83910905991336695152) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-2171505383546056992)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 28826422431916698176) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 34613384590260458416) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)
      sdZero6))

def specDual7West_c56 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 11212392364539926380) (.leaf 0)) (.node (.leaf (-238284903723872669802)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 155873886188930273702)) (.node (.leaf 211162047489519046560) (.leaf 0))))
            (.node (.node sdZero1 (.node (.leaf 0) (.leaf (-115748169377199814386)))) (.node sdZero1 (.node (.leaf 84252086405228402980) (.leaf 0)))))
          (.node
            (.node (.node (.node (.leaf 431824921210046267827) (.leaf (-354158238057896429758))) sdZero1) (.node (.node (.leaf 456235232345456140449) (.leaf 0)) (.node (.leaf 203679958612611143508) (.leaf 0))))
            (.node (.node (.node (.leaf (-251703801934133617851)) (.leaf 167891725473608777832)) sdZero1) (.node (.node (.leaf (-45523982306282117785)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 23609291342081691696) (.leaf 0)) (.node (.leaf 209756104397321521910) (.leaf 142079638164252898200))) (.node sdZero1 (.node (.leaf (-96638268066882547126)) (.leaf 0))))
            (.node (.node (.node (.leaf 89396422589647241819) (.leaf 196726932239041178754)) sdZero1) (.node (.node (.leaf 233326387983239233825) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-267539586127134011651)) (.leaf 0)) (.node (.leaf 194386929890502908750) (.leaf 0))) (.node (.node (.leaf (-190552983811028889971)) (.leaf 0)) sdZero1))
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 52670107505421918832) (.leaf 0))) (.node (.node (.leaf 46513231724829824512) (.leaf 428804560036536831072)) (.node (.leaf (-53228946355370936560)) (.leaf 0))))
            (.node (.node (.node (.leaf (-180452953817962269544)) (.leaf 0)) (.node (.leaf (-28465709318030356744)) (.leaf 0))) (.node (.node (.leaf (-199978010021907248144)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-25304230147830431664))) (.node (.leaf (-296939292826581050928)) (.leaf 0))) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-26015753837910735064)) (.leaf 0)) (.node (.leaf 143087447339387486704) (.leaf 0))) (.node (.node (.leaf (-144825981637536799944)) (.leaf 0)) sdZero1))
            sdZero3)
          sdZero4)))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 513264785797808985048)) sdZero1) (.node (.node (.leaf (-43951827905559865104)) (.leaf (-757819954553657741880))) (.node (.leaf 483168103902761608680) (.leaf 0))))
            (.node (.node (.node (.leaf (-186249540218763152272)) (.leaf 0)) (.node (.leaf (-257534761256050236960)) (.leaf 0))) (.node (.node (.leaf (-62327444088052369872)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 298955300565664589832) (.leaf 75181525306894273232)) (.node (.leaf 21658748240487194120) (.leaf 0))) (.node (.node (.leaf 202046330526078877096) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 429465130895716833944) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-56625142226321759800)) (.leaf 263100557548729013232)) (.node (.leaf (-289944121659990332152)) (.leaf 0))) (.node (.node (.leaf (-89862218104387314640)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 229127215277495676088) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-108753421189701975664)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-9100042309089862200)) (.leaf 0)) (.node (.leaf (-608828353766955397752)) (.leaf 0))) (.node (.node (.leaf (-83135125017653235048)) (.leaf 0)) sdZero1))
            sdZero3)
          sdZero4)
        (.node
          (.node
            (.node (.node (.node (.leaf 161583624453268855288) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

def specDual7West_c57 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 74647705028615608112) (.leaf (-59985832128373711296)))) (.node (.node (.leaf 49344619051053164496) (.leaf (-41364020546308539936))) sdZero1))
            (.node (.node (.node (.leaf (-241431547078646106640)) (.leaf 166009044368915066848)) (.node (.leaf 48444410409922881104) (.leaf 0))) (.node (.node (.leaf 25639738479433532384) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-231433027736141411488)) (.leaf 190850872233630765136)) (.node (.leaf (-456932760072197429104)) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-35828917703345089184)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 2175727393732173792) (.leaf (-31916246377798987728))) sdZero1) (.node (.node (.leaf (-38893652595741420720)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 87127039183202683280) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-114541745450918861024)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 126667999230218090496) (.leaf 511274604297909844448)) (.node (.leaf (-243469421145918222496)) (.leaf 0))) (.node (.node (.leaf (-104110190532601260848)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 63970959322831922240) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 89881897161102618928) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-104751596018233767264)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-127300223620888031904)) (.leaf 91321518496812487968)) (.node (.leaf (-387179208344398441968)) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf 75596627585141593648) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-25229423869014725424)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 24417163303001394032) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-51177631760819571584)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)))

def specDual7West_c58 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 55174248406086007848) (.leaf 0)) (.node (.leaf 0) (.leaf (-322841519393422117184)))) (.node (.node (.leaf 75837937988609623840) (.leaf 257086020614285800800)) sdZero1))
            (.node (.node (.node (.leaf 86069665112409901552) (.leaf 145828181719977023056)) (.node (.leaf 444087922843984481984) (.leaf 0))) (.node (.node (.leaf (-276511470894533166640)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 27220311273168182920) (.leaf (-95240924944119203792))) (.node (.leaf 45578579284454654560) (.leaf 0))) (.node (.node (.leaf 123169413849377848976) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 46912764091553534304) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf 56774314638225675360)) (.node (.leaf 37116364734291718400) (.leaf 0))) (.node (.node (.leaf 14462157101481836016) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 50112710533400292160) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-6645561749436412640)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-45435694238687092512)) (.leaf 145181399290389897184)) (.node (.leaf (-15273117531690578896)) (.leaf 0))) (.node (.node (.leaf (-49265694069272350128)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 15891818129568433712) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 60551439001449646624) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-15850394246204997280)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 0) (.leaf (-62215672579276271008))) (.node (.leaf 37261083715853681504) (.leaf 0))) (.node (.node (.leaf 49472618565839168320) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-23759206993365931744)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-54807453319356619680)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-39696062570424148832)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 2056969477529449008) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)))

def specDual7West_c59 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-60829338694897712704)) (.leaf 285456482950221611520)) (.node (.leaf 313749203431635047088) (.leaf 0))) (.node (.node (.leaf (-44228275592230678352)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 134161885445074768032) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-73968025578166492640)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 1793106170911178240) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-30673727612468194272)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 14993228654476751344) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)
      sdZero6))

def specDual7West_c60 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-5615778239483851232)) (.leaf 0)) sdZero1) (.node (.node (.leaf (-76360588292575278896)) (.leaf 0)) (.node (.leaf 74179480065497490048) (.leaf 0))))
            (.node (.node (.node (.leaf 61045140156466420320) (.leaf 139594729558443911392)) (.node (.leaf 287385066282344343008) (.leaf 0))) (.node (.node (.leaf (-329578943603712530400)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-803202229843118520)) (.leaf (-76977376560297360992))) (.node (.leaf 18634415406531861088) (.leaf 0))) (.node (.node (.leaf 146708684943236345760) (.leaf 0)) sdZero1))
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-14923771870109825904)) (.leaf 66051206979673762176)) (.node (.leaf 84852414382657750176) (.leaf 0))) (.node (.node (.leaf 37644386012058883744) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 107319382081986049696) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-80822756168804994624)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-43091312251039350944)) (.leaf 105456525480055113408)) (.node (.leaf (-120595889892389298176)) (.leaf 0))) (.node (.node (.leaf (-10323653809749043360)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-11012207745889715744)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 23671909667913956288) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-8707149697402108896)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 26376200585171262384) (.leaf 0)) (.node (.leaf 48383511173683907584) (.leaf 0))) (.node (.node (.leaf 3559452894643542976) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 52012121438417346432) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-32787131519568764928)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-9832611610291330880)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 59711821288189038496) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)))

def specDual7West_c61 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 3928730703164702360) (.leaf 0)) (.node (.leaf 24259870069124841376) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf 73249969111604261120) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-41278592893594388864)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 30688147956983415232) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 34862323110045853440) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 80904507821089234256) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)
      sdZero6))

def specDual7West_c62 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 131925307013919524576) (.leaf 0))) (.node (.node (.leaf (-106437177178690615824)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 276858201607979346816) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 22720268419801592296) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 14546589210895358160) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-16178932108290877472)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 12914246313499838848) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)
      sdZero6))

def specDual7West_c63 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-15535205772824902360)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4)
        sdZero5)
      sdZero6)
    sdZero7)

/-- Spectral dual witness ruling out west-shifted order-7 coboundaries of width `≤ 12`. -/
def specDual7West : Vec 14 :=
(.node (.node (.node (.node (.node (.node specDual7West_c0 specDual7West_c1) (.node specDual7West_c2 specDual7West_c3)) (.node (.node specDual7West_c4 specDual7West_c5) (.node specDual7West_c6 specDual7West_c7))) (.node (.node (.node specDual7West_c8 specDual7West_c9) (.node specDual7West_c10 specDual7West_c11)) (.node (.node specDual7West_c12 specDual7West_c13) (.node specDual7West_c14 specDual7West_c15)))) (.node (.node (.node (.node specDual7West_c16 specDual7West_c17) (.node specDual7West_c18 specDual7West_c19)) (.node (.node specDual7West_c20 specDual7West_c21) (.node specDual7West_c22 specDual7West_c23))) (.node (.node (.node specDual7West_c24 specDual7West_c25) (.node specDual7West_c26 specDual7West_c27)) (.node (.node specDual7West_c28 specDual7West_c29) (.node specDual7West_c30 specDual7West_c31))))) (.node (.node (.node (.node (.node specDual7West_c32 specDual7West_c33) (.node specDual7West_c34 specDual7West_c35)) (.node (.node specDual7West_c36 specDual7West_c37) (.node specDual7West_c38 specDual7West_c39))) (.node (.node (.node specDual7West_c40 specDual7West_c41) (.node specDual7West_c42 specDual7West_c43)) (.node (.node specDual7West_c44 specDual7West_c45) (.node specDual7West_c46 specDual7West_c47)))) (.node (.node (.node (.node specDual7West_c48 specDual7West_c49) (.node specDual7West_c50 specDual7West_c51)) (.node (.node specDual7West_c52 specDual7West_c53) (.node specDual7West_c54 specDual7West_c55))) (.node (.node (.node specDual7West_c56 specDual7West_c57) (.node specDual7West_c58 specDual7West_c59)) (.node (.node specDual7West_c60 specDual7West_c61) (.node specDual7West_c62 specDual7West_c63))))))

/-- Lower leaf bound check for `specDual7West`. -/
theorem specDual7West_min_gt : decide (-(B7West : Int) < Vec.minVal specDual7West) = true := by
  decide +kernel

/-- Upper leaf bound check for `specDual7West`. -/
theorem specDual7West_max_lt : decide (Vec.maxVal specDual7West < (B7West : Int)) = true := by
  decide +kernel

/-- All entries of `specDual7West` at Hamming weight `≥ 7` vanish. -/
theorem specDual7West_high_zero : allHighZero 7 specDual7West = true := by
  decide +kernel

/-- The unit-mask entry of `specDual7West` at index `2` is nonzero. -/
theorem specDual7West_unit_ne_zero : decide (unitMaskLeaf specDual7West 2 ≠ 0) = true := by
  decide +kernel

/-- Packed adjoint kernel check for `specDual7West`. -/
theorem specDual7West_adj_packed_ok :
    (adjPullPacked dLaneBits 12 (dFwhtPacked B7West specDual7West) ==
      adjPadPacked dLaneBits 12 (dFwhtPacked B7West specDual7West)) = true := by
  have hcheck : (let pk := dFwhtPacked B7West specDual7West
      adjPullPacked dLaneBits 12 pk == adjPadPacked dLaneBits 12 pk) = true := by
    decide +kernel
  exact hcheck

/-- Interior spectral dual witness for order `2`, width `2`, and spin index `0`. -/
def specDual_d2_i0 : Vec 4 :=
(.node
    (.node (.node sdZero1 (.node (.leaf 1) (.leaf 0))) (.node (.node (.leaf (-2)) (.leaf 0)) sdZero1))
    (.node (.node (.node (.leaf 4) (.leaf 0)) sdZero1) sdZero2))

/-- Verification check for `specDual_d2_i0`. -/
theorem specDual_d2_i0_ok : checkSmallSpecDual 2 2 0 specDual_d2_i0 = true := by
  decide +kernel

/-- Interior spectral dual witness for order `2`, width `2`, and spin index `2`. -/
def specDual_d2_i2 : Vec 4 :=
(.node
    (.node (.node sdZero1 (.node (.leaf 1) (.leaf 0))) (.node (.node (.leaf (-2)) (.leaf 0)) sdZero1))
    (.node (.node (.node (.leaf 4) (.leaf 0)) sdZero1) sdZero2))

/-- Verification check for `specDual_d2_i2`. -/
theorem specDual_d2_i2_ok : checkSmallSpecDual 2 2 2 specDual_d2_i2 = true := by
  decide +kernel

/-- Interior spectral dual witness for order `3`, width `4`, and spin index `0`. -/
def specDual_d3_i0 : Vec 6 :=
(.node
    (.node
      (.node
        (.node (.node sdZero1 (.node (.leaf 5) (.leaf 0))) (.node (.node (.leaf 2) (.leaf 0)) (.node (.leaf 12) (.leaf 0))))
        (.node (.node (.node (.leaf (-8)) (.leaf 0)) (.node (.leaf (-28)) (.leaf 0))) (.node (.node (.leaf 24) (.leaf 0)) sdZero1)))
      (.node
        (.node (.node (.node (.leaf 8) (.leaf 0)) sdZero1) (.node (.node (.leaf (-56)) (.leaf 0)) sdZero1))
        (.node (.node (.node (.leaf 48) (.leaf 0)) sdZero1) sdZero2)))
    (.node
      (.node
        (.node (.node (.node (.leaf 16) (.leaf 0)) (.node (.leaf (-48)) (.leaf 0))) sdZero2)
        (.node (.node (.node (.leaf (-64)) (.leaf 0)) sdZero1) sdZero2))
      (.node
        (.node (.node (.node (.leaf 96) (.leaf 0)) sdZero1) sdZero2)
        sdZero3)))

/-- Verification check for `specDual_d3_i0`. -/
theorem specDual_d3_i0_ok : checkSmallSpecDual 3 4 0 specDual_d3_i0 = true := by
  decide +kernel

/-- Interior spectral dual witness for order `3`, width `4`, and spin index `2`. -/
def specDual_d3_i2 : Vec 6 :=
(.node
    (.node
      (.node
        (.node (.node sdZero1 (.node (.leaf (-5)) (.leaf 0))) (.node (.node (.leaf (-2)) (.leaf 0)) (.node (.leaf (-12)) (.leaf 0))))
        (.node (.node (.node (.leaf 8) (.leaf 0)) (.node (.leaf 28) (.leaf 0))) (.node (.node (.leaf (-24)) (.leaf 0)) sdZero1)))
      (.node
        (.node (.node (.node (.leaf (-8)) (.leaf 0)) sdZero1) (.node (.node (.leaf 56) (.leaf 0)) sdZero1))
        (.node (.node (.node (.leaf (-48)) (.leaf 0)) sdZero1) sdZero2)))
    (.node
      (.node
        (.node (.node (.node (.leaf (-16)) (.leaf 0)) (.node (.leaf 48) (.leaf 0))) sdZero2)
        (.node (.node (.node (.leaf 64) (.leaf 0)) sdZero1) sdZero2))
      (.node
        (.node (.node (.node (.leaf (-96)) (.leaf 0)) sdZero1) sdZero2)
        sdZero3)))

/-- Verification check for `specDual_d3_i2`. -/
theorem specDual_d3_i2_ok : checkSmallSpecDual 3 4 2 specDual_d3_i2 = true := by
  decide +kernel

/-- Interior spectral dual witness for order `3`, width `4`, and spin index `3`. -/
def specDual_d3_i3 : Vec 6 :=
(.node
    (.node
      (.node
        (.node (.node sdZero1 (.node (.leaf 5) (.leaf 0))) (.node (.node (.leaf 2) (.leaf 0)) (.node (.leaf 12) (.leaf 0))))
        (.node (.node (.node (.leaf (-8)) (.leaf 0)) (.node (.leaf (-28)) (.leaf 0))) (.node (.node (.leaf 24) (.leaf 0)) sdZero1)))
      (.node
        (.node (.node (.node (.leaf 8) (.leaf 0)) sdZero1) (.node (.node (.leaf (-56)) (.leaf 0)) sdZero1))
        (.node (.node (.node (.leaf 48) (.leaf 0)) sdZero1) sdZero2)))
    (.node
      (.node
        (.node (.node (.node (.leaf 16) (.leaf 0)) (.node (.leaf (-48)) (.leaf 0))) sdZero2)
        (.node (.node (.node (.leaf (-64)) (.leaf 0)) sdZero1) sdZero2))
      (.node
        (.node (.node (.node (.leaf 96) (.leaf 0)) sdZero1) sdZero2)
        sdZero3)))

/-- Verification check for `specDual_d3_i3`. -/
theorem specDual_d3_i3_ok : checkSmallSpecDual 3 4 3 specDual_d3_i3 = true := by
  decide +kernel

/-- Interior spectral dual witness for order `4`, width `6`, and spin index `0`. -/
def specDual_d4_i0 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 549) (.leaf 0))) (.node (.node (.leaf (-1000)) (.leaf 0)) (.node (.leaf 98) (.leaf 0))))
            (.node (.node (.node (.leaf 780) (.leaf 0)) (.node (.leaf (-1416)) (.leaf 0))) (.node (.node (.leaf 196) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 960) (.leaf (-1144))) sdZero1) (.node (.node (.leaf (-416)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 1664) (.leaf 0)) (.node (.leaf (-208)) (.leaf 0))) (.node (.node (.leaf 1272) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 240) (.leaf (-416))) sdZero1) sdZero2)
            (.node (.node (.node (.leaf 544) (.leaf 0)) (.node (.leaf 576) (.leaf 0))) (.node (.node (.leaf (-208)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 2576) (.leaf 0)) (.node (.leaf (-192)) (.leaf 0))) (.node (.node (.leaf 208) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-960)) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-1080)) (.leaf 768)) sdZero1) sdZero2)
            (.node (.node (.node (.leaf 1464) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-104)) (.leaf 0)) sdZero1) (.node (.node (.leaf (-768)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 1880) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 656) (.leaf 0)) sdZero1) (.node (.node (.leaf 768) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-416)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-1152)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 640) (.leaf 0)) (.node (.leaf (-784)) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-1616)) (.leaf 0)) (.node (.leaf (-1168)) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf 3168) (.leaf 0)) (.node (.leaf 1952) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-1952)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-752)) (.leaf 0)) (.node (.leaf 1728) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf 672) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-1568)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-528)) (.leaf 0)) (.node (.leaf 896) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-1120)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 832) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-240)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

/-- Verification check for `specDual_d4_i0`. -/
theorem specDual_d4_i0_ok : checkSmallSpecDual 4 6 0 specDual_d4_i0 = true := by
  decide +kernel

/-- Interior spectral dual witness for order `4`, width `6`, and spin index `2`. -/
def specDual_d4_i2 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 549) (.leaf 0))) (.node (.node (.leaf (-1000)) (.leaf 0)) (.node (.leaf 98) (.leaf 0))))
            (.node (.node (.node (.leaf 780) (.leaf 0)) (.node (.leaf (-1416)) (.leaf 0))) (.node (.node (.leaf 196) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 960) (.leaf (-1144))) sdZero1) (.node (.node (.leaf (-416)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 1664) (.leaf 0)) (.node (.leaf (-208)) (.leaf 0))) (.node (.node (.leaf 1272) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 240) (.leaf (-416))) sdZero1) sdZero2)
            (.node (.node (.node (.leaf 544) (.leaf 0)) (.node (.leaf 576) (.leaf 0))) (.node (.node (.leaf (-208)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 2576) (.leaf 0)) (.node (.leaf (-192)) (.leaf 0))) (.node (.node (.leaf 208) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-960)) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-1080)) (.leaf 768)) sdZero1) sdZero2)
            (.node (.node (.node (.leaf 1464) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-104)) (.leaf 0)) sdZero1) (.node (.node (.leaf (-768)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 1880) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 656) (.leaf 0)) sdZero1) (.node (.node (.leaf 768) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-416)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-1152)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 640) (.leaf 0)) (.node (.leaf (-784)) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-1616)) (.leaf 0)) (.node (.leaf (-1168)) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf 3168) (.leaf 0)) (.node (.leaf 1952) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-1952)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-752)) (.leaf 0)) (.node (.leaf 1728) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf 672) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-1568)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-528)) (.leaf 0)) (.node (.leaf 896) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-1120)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 832) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-240)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

/-- Verification check for `specDual_d4_i2`. -/
theorem specDual_d4_i2_ok : checkSmallSpecDual 4 6 2 specDual_d4_i2 = true := by
  decide +kernel

/-- Interior spectral dual witness for order `4`, width `6`, and spin index `3`. -/
def specDual_d4_i3 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 549) (.leaf 0))) (.node (.node (.leaf (-1000)) (.leaf 0)) (.node (.leaf 98) (.leaf 0))))
            (.node (.node (.node (.leaf 780) (.leaf 0)) (.node (.leaf (-1416)) (.leaf 0))) (.node (.node (.leaf 196) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 960) (.leaf (-1144))) sdZero1) (.node (.node (.leaf (-416)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 1664) (.leaf 0)) (.node (.leaf (-208)) (.leaf 0))) (.node (.node (.leaf 1272) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 240) (.leaf (-416))) sdZero1) sdZero2)
            (.node (.node (.node (.leaf 544) (.leaf 0)) (.node (.leaf 576) (.leaf 0))) (.node (.node (.leaf (-208)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 2576) (.leaf 0)) (.node (.leaf (-192)) (.leaf 0))) (.node (.node (.leaf 208) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-960)) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-1080)) (.leaf 768)) sdZero1) sdZero2)
            (.node (.node (.node (.leaf 1464) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-104)) (.leaf 0)) sdZero1) (.node (.node (.leaf (-768)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 1880) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 656) (.leaf 0)) sdZero1) (.node (.node (.leaf 768) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-416)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-1152)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 640) (.leaf 0)) (.node (.leaf (-784)) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-1616)) (.leaf 0)) (.node (.leaf (-1168)) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf 3168) (.leaf 0)) (.node (.leaf 1952) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-1952)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-752)) (.leaf 0)) (.node (.leaf 1728) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf 672) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-1568)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-528)) (.leaf 0)) (.node (.leaf 896) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-1120)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 832) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-240)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

/-- Verification check for `specDual_d4_i3`. -/
theorem specDual_d4_i3_ok : checkSmallSpecDual 4 6 3 specDual_d4_i3 = true := by
  decide +kernel

/-- Interior spectral dual witness for order `4`, width `6`, and spin index `4`. -/
def specDual_d4_i4 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf 549) (.leaf 0))) (.node (.node (.leaf (-1000)) (.leaf 0)) (.node (.leaf 98) (.leaf 0))))
            (.node (.node (.node (.leaf 780) (.leaf 0)) (.node (.leaf (-1416)) (.leaf 0))) (.node (.node (.leaf 196) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 960) (.leaf (-1144))) sdZero1) (.node (.node (.leaf (-416)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 1664) (.leaf 0)) (.node (.leaf (-208)) (.leaf 0))) (.node (.node (.leaf 1272) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf 240) (.leaf (-416))) sdZero1) sdZero2)
            (.node (.node (.node (.leaf 544) (.leaf 0)) (.node (.leaf 576) (.leaf 0))) (.node (.node (.leaf (-208)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf 2576) (.leaf 0)) (.node (.leaf (-192)) (.leaf 0))) (.node (.node (.leaf 208) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-960)) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-1080)) (.leaf 768)) sdZero1) sdZero2)
            (.node (.node (.node (.leaf 1464) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-104)) (.leaf 0)) sdZero1) (.node (.node (.leaf (-768)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 1880) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 656) (.leaf 0)) sdZero1) (.node (.node (.leaf 768) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-416)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-1152)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 640) (.leaf 0)) (.node (.leaf (-784)) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-1616)) (.leaf 0)) (.node (.leaf (-1168)) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf 3168) (.leaf 0)) (.node (.leaf 1952) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-1952)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-752)) (.leaf 0)) (.node (.leaf 1728) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf 672) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-1568)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-528)) (.leaf 0)) (.node (.leaf 896) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-1120)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 832) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf (-240)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

/-- Verification check for `specDual_d4_i4`. -/
theorem specDual_d4_i4_ok : checkSmallSpecDual 4 6 4 specDual_d4_i4 = true := by
  decide +kernel

/-- Interior spectral dual witness for order `4`, width `6`, and spin index `5`. -/
def specDual_d4_i5 : Vec 8 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node (.node sdZero1 (.node (.leaf (-549)) (.leaf 0))) (.node (.node (.leaf 1000) (.leaf 0)) (.node (.leaf (-98)) (.leaf 0))))
            (.node (.node (.node (.leaf (-780)) (.leaf 0)) (.node (.leaf 1416) (.leaf 0))) (.node (.node (.leaf (-196)) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-960)) (.leaf 1144)) sdZero1) (.node (.node (.leaf 416) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-1664)) (.leaf 0)) (.node (.leaf 208) (.leaf 0))) (.node (.node (.leaf (-1272)) (.leaf 0)) sdZero1))))
        (.node
          (.node
            (.node (.node (.node (.leaf (-240)) (.leaf 416)) sdZero1) sdZero2)
            (.node (.node (.node (.leaf (-544)) (.leaf 0)) (.node (.leaf (-576)) (.leaf 0))) (.node (.node (.leaf 208) (.leaf 0)) sdZero1)))
          (.node
            (.node (.node (.node (.leaf (-2576)) (.leaf 0)) (.node (.leaf 192) (.leaf 0))) (.node (.node (.leaf (-208)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 960) (.leaf 0)) sdZero1) sdZero2))))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 1080) (.leaf (-768))) sdZero1) sdZero2)
            (.node (.node (.node (.leaf (-1464)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 104) (.leaf 0)) sdZero1) (.node (.node (.leaf 768) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf (-1880)) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf (-656)) (.leaf 0)) sdZero1) (.node (.node (.leaf (-768)) (.leaf 0)) sdZero1))
            (.node (.node (.node (.leaf 416) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 1152) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))))
    (.node
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf (-640)) (.leaf 0)) (.node (.leaf 784) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf 1616) (.leaf 0)) (.node (.leaf 1168) (.leaf 0))) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-3168)) (.leaf 0)) (.node (.leaf (-1952)) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf 1952) (.leaf 0)) sdZero1) sdZero2)))
        (.node
          (.node
            (.node (.node (.node (.leaf 752) (.leaf 0)) (.node (.leaf (-1728)) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf (-672)) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf 1568) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)))
      (.node
        (.node
          (.node
            (.node (.node (.node (.leaf 528) (.leaf 0)) (.node (.leaf (-896)) (.leaf 0))) sdZero2)
            (.node (.node (.node (.leaf 1120) (.leaf 0)) sdZero1) sdZero2))
          (.node
            (.node (.node (.node (.leaf (-832)) (.leaf 0)) sdZero1) sdZero2)
            sdZero3))
        (.node
          (.node
            (.node (.node (.node (.leaf 240) (.leaf 0)) sdZero1) sdZero2)
            sdZero3)
          sdZero4))))

/-- Verification check for `specDual_d4_i5`. -/
theorem specDual_d4_i5_ok : checkSmallSpecDual 4 6 5 specDual_d4_i5 = true := by
  decide +kernel

/-- Interior spectral dual witness for order `5`, width `8`, and spin index `0`. -/
def specDual_d5_i0 : Vec 10 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node sdZero1 (.node (.leaf 1259917593238894439) (.leaf 0))) (.node (.node (.leaf (-2546583308638086706)) (.leaf (-128404057070665318))) (.node (.leaf 236763923731482370) (.leaf (-135107988821114880)))))
                (.node (.node (.node (.leaf 678241022700365941) (.leaf (-46164767716968268))) (.node (.leaf (-4799668267280995559)) (.leaf 27021597764222976))) (.node (.node (.leaf 438706845060449060) (.leaf 0)) (.node (.leaf (-53964172355260972)) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf 3167788874334440016) (.leaf (-7080972911052650432))) (.node (.leaf (-55678768458237549)) (.leaf (-38280596832649216)))) (.node (.node (.leaf (-564753731190432765)) (.leaf 149125156367870952)) (.node (.leaf 2433758368082592) (.leaf 155099265834989703))))
                (.node (.node (.node (.leaf 3009841675568328870) (.leaf (-153875280973006750))) (.node (.leaf (-2656961283991396588)) (.leaf (-143037884323198746)))) (.node (.node (.leaf 2079182975357275793) (.leaf 14503336388742266)) (.node (.leaf 43855757139835470) (.leaf 0))))))
            (.node
              (.node
                (.node (.node (.node (.leaf 1453990658110766365) (.leaf (-720476581079284017))) (.node (.leaf (-577963743864166433)) (.leaf (-86873379844858708)))) (.node (.node (.leaf (-1130370557341698148)) (.leaf (-191448708781010894))) (.node (.leaf (-1287727351342400480)) (.leaf (-129598504834919521)))))
                (.node (.node (.node (.leaf 7047584287947409820) (.leaf 175186499837147129)) (.node (.leaf 1067851155753813538) (.leaf 171811671653039942))) (.node (.node (.leaf 2548433298299953209) (.leaf 34905768648542028)) (.node (.leaf 129611851687113606) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf 2671802364505319628) (.leaf 5067942509230968765)) (.node (.leaf 650826582086970576) (.leaf 29137163641275694))) (.node (.node (.leaf 452841179457188629) (.leaf 154251158773860172)) (.node (.leaf 62085412759134964) (.leaf 0))))
                (.node (.node (.node (.leaf (-1929818245673083051)) (.leaf (-142986416632592564))) (.node (.leaf 384881552658621432) (.leaf 0))) (.node (.node (.leaf (-1919301204438908125)) (.leaf 0)) sdZero1)))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-4727623088414231368)) (.leaf 5272047031944712401)) (.node (.leaf (-1610068423244366227)) (.leaf (-260924856132874377)))) (.node (.node (.leaf 855311471782782213) (.leaf 58657591611903900)) (.node (.leaf 668884706882425310) (.leaf 68657328373275669))))
                (.node (.node (.node (.leaf 5626008931947049137) (.leaf 445628679937516946)) (.node (.leaf 582061844962037217) (.leaf 596785105834628619))) (.node (.node (.leaf 2144390516936313690) (.leaf (-2592587995239701089))) (.node (.leaf 33856020378463700) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf 2228644440856359199) (.leaf (-8381232295481190857))) (.node (.leaf 286171487525679841) (.leaf 127223817936795828))) (.node (.node (.leaf 2458979437505070359) (.leaf 491747723036720400)) (.node (.leaf (-138135940914318759)) (.leaf 0))))
                (.node (.node (.node (.leaf 19550932515366384) (.leaf 133808744969136964)) (.node (.leaf 255150289906158327) (.leaf 0))) (.node (.node (.leaf (-2839455677458094169)) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf (-2175120674250417051)) (.leaf 1903720733706113443)) (.node (.leaf 81023891469739052) (.leaf (-487159357163323556)))) (.node (.node (.leaf (-2191477518383680142)) (.leaf 39716667350775679)) (.node (.leaf (-130507196885373388)) (.leaf 0))))
                (.node (.node (.node (.leaf 6992104495060891163) (.leaf 462736653450297485)) (.node (.leaf 2751113774943780165) (.leaf 0))) (.node (.node (.leaf 244949155999053355) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-1873165538798640786)) (.leaf 1060106298466427)) (.node (.leaf 3175383722637969216) (.leaf 0))) (.node (.node (.leaf 2366286153838256781) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 787284894851667253) (.leaf 0)) sdZero1) sdZero2)))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-10273810272665491555)) (.leaf (-3019329679102156842))) (.node (.leaf (-1646689671272372993)) (.leaf (-273471801108228522)))) (.node (.node (.leaf 161386632623379506) (.leaf 6965870075598560972)) (.node (.leaf (-110171290881064883)) (.leaf 230699059029558141))))
                (.node (.node (.node (.leaf 487686543187299201) (.leaf (-4660689798969739954))) (.node (.leaf (-304545632773940262)) (.leaf 60606121950416933))) (.node (.node (.leaf 49516691159752661) (.leaf 8987111170017183103)) (.node (.leaf (-272240094283752850)) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf 597718367564759977) (.leaf 1442652813162162852)) (.node (.leaf 147952661589918598) (.leaf (-167630338674885861)))) (.node (.node (.leaf 351657132114058920) (.leaf (-194735345602069062))) (.node (.leaf (-32803382368220927)) (.leaf 0))))
                (.node (.node (.node (.leaf 424465049009613658) (.leaf 24775166440471429)) (.node (.leaf 116451462256731780) (.leaf 0))) (.node (.node (.leaf (-125099921839416025)) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf (-6643437375800318736)) (.leaf 3807491550925710054)) (.node (.leaf 457647973446930332) (.leaf (-319500334888564260)))) (.node (.node (.leaf (-1185616269730612581)) (.leaf (-53172808000028893))) (.node (.leaf (-119628262549545562)) (.leaf 0))))
                (.node (.node (.node (.leaf (-1438246019860071926)) (.leaf (-192934932490173958))) (.node (.leaf (-206093413415144282)) (.leaf 0))) (.node (.node (.leaf (-988149099413393356)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-2350041870004420250)) (.leaf 79884554158799438)) (.node (.leaf 723554566609199761) (.leaf 0))) (.node (.node (.leaf 2218177854374265181) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 6108156807535383797) (.leaf 0)) sdZero1) sdZero2))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-7841768459877404692)) (.leaf (-179043740815130647))) (.node (.leaf (-1266888292742776835)) (.leaf (-59857525153477100)))) (.node (.node (.leaf (-2649524322229567859)) (.leaf (-846779212605486683))) (.node (.leaf (-506049309972710182)) (.leaf 0))))
                (.node (.node (.node (.leaf 116357726677125311) (.leaf (-494367114998085155))) (.node (.leaf 12518165625247134) (.leaf 0))) (.node (.node (.leaf 72663082855536199) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-8591883831590574376)) (.leaf 255058076317078594)) (.node (.leaf (-225194808119706126)) (.leaf 0))) (.node (.node (.leaf 1695133887320833318) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 2635759751791104682) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf (-5243850613816230863)) (.leaf 165527355296477111)) (.node (.leaf 568131631717115879) (.leaf 0))) (.node (.node (.leaf 1824773480686199304) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-2193463279210696890)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 1041814383108888480) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))))
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 11613998657252033554) (.leaf (-13488480524483100348))) (.node (.leaf 13997472332486386415) (.leaf 471528189247979894))) (.node (.node (.leaf 9202824172703674164) (.leaf 12881482433019695155)) (.node (.leaf (-256716664905801008)) (.leaf (-1078693837286308274)))))
                (.node (.node (.node (.leaf (-5971684653661393593)) (.leaf (-2744383539954529648))) (.node (.leaf 785425115746713978) (.leaf (-169506703469760280)))) (.node (.node (.leaf 3001258383257944305) (.leaf 3572730752089683423)) (.node (.leaf (-197430549386712447)) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf (-4703320034865440538)) (.leaf 1204354659422428530)) (.node (.leaf (-436325122333561361)) (.leaf 1204354659422428530))) (.node (.node (.leaf (-581223790887439968)) (.leaf 636768044139613979)) (.node (.leaf 124434499773658222) (.leaf 0))))
                (.node (.node (.node (.leaf (-3682313118598673937)) (.leaf (-674367573568676623))) (.node (.leaf 350186157902583127) (.leaf 0))) (.node (.node (.leaf (-563500441782125569)) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf (-268601911531712612)) (.leaf 375089641467811802)) (.node (.leaf 54048938601287318) (.leaf (-517877618877235008)))) (.node (.node (.leaf 1288306682068952106) (.leaf 507801953141360476)) sdZero1))
                (.node (.node (.node (.leaf 859830552295627248) (.leaf (-644869674063180168))) (.node (.leaf 363497499963098532) (.leaf 0))) (.node (.node (.leaf (-464086126371147908)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-2692659864893201152)) (.leaf (-60887493503720220))) (.node (.leaf 263258774264691192) (.leaf 0))) (.node (.node (.leaf 302423922150012636) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 285999285777958676) (.leaf 0)) sdZero1) sdZero2))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-5283296602827465914)) (.leaf 3023715321728235006)) (.node (.leaf (-78784221708383432)) (.leaf 155663742558012810))) (.node (.node (.leaf 1104881916070684504) (.leaf 296610267398386688)) (.node (.leaf (-147977495849111914)) (.leaf 0))))
                (.node (.node (.node (.leaf (-327558906726956748)) (.leaf (-1212685264387333532))) (.node (.leaf 374205772902671446) (.leaf 0))) (.node (.node (.leaf 1972040229539953476) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-2193827817739017916)) (.leaf 315434872386993976)) (.node (.leaf (-425440690318825884)) (.leaf 0))) (.node (.node (.leaf (-164562544506578105)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-2548590115798109907)) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf 67435533155118886) (.leaf (-332526448502545044))) (.node (.leaf (-46635018087593020)) (.leaf 0))) (.node (.node (.leaf 3012838988217711753) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 3523335368747018467) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 602303689047550360) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-9566347913314849650)) (.leaf 2276806786494680492)) (.node (.leaf (-5269323351333344014)) (.leaf 542598988852118420))) (.node (.node (.leaf 4335661529869199885) (.leaf 2039230581017243512)) (.node (.leaf 15695330716969128) (.leaf 0))))
                (.node (.node (.node (.leaf 34264111512241415) (.leaf (-1458196341139789106))) (.node (.leaf 200477451396814680) (.leaf 0))) (.node (.node (.leaf 542954901683276454) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-3702357536694568)) (.leaf (-512869748152587936))) sdZero1) (.node (.node (.leaf 321405982007284056) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-258605728620505072)) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf 1113927674196474826) (.leaf 440322097428851334)) (.node (.leaf 445230990472998) (.leaf 0))) (.node (.node (.leaf (-887050762349636067)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-1478950409061223067)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-3184670313850527044)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 5916022628063366008) (.leaf (-408007298700234484))) (.node (.leaf (-300832856430521552)) (.leaf 0))) (.node (.node (.leaf 1006526164309183288) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-6823510983035426064)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-2279851087988594412)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf (-2831990227439912288)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 1) (.leaf 1736558940459456278)) (.node (.leaf (-2978054517675284954)) (.leaf 218378857309704242))) (.node (.node (.leaf 14803924869408105025) (.leaf (-11724911641771380))) (.node (.leaf (-71586753555259915)) (.leaf 96361479415120524))))
                (.node (.node (.node (.leaf (-350683035634589275)) (.leaf 1743076599512969770)) (.node (.leaf (-2702203523713770215)) (.leaf 151018307599226882))) (.node (.node (.leaf (-1222939210580302022)) (.leaf (-873748855483820494))) (.node (.leaf 142027036003323486) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf (-2180928939511753230)) (.leaf (-2135296957307398205))) (.node (.leaf 3273358071969736981) (.leaf (-807136870805949562)))) (.node (.node (.leaf 1201995795756088583) (.leaf 1524769452377850341)) (.node (.leaf (-1159941607336944122)) (.leaf 0))))
                (.node (.node (.node (.leaf (-1473917206164906777)) (.leaf (-720433963369805462))) (.node (.leaf 572292168038365897) (.leaf 0))) (.node (.node (.leaf 720433963369805462) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf (-3394486239966023664)) (.leaf (-3802095878075123752))) (.node (.leaf 1450724341833977692) (.leaf 341247735618106752))) (.node (.node (.leaf 1666842613654716082) (.leaf 223090091140727056)) (.node (.leaf 727832314390328000) (.leaf 0))))
                (.node (.node (.node (.leaf 4807548382196069586) (.leaf 1036615171846273092)) (.node (.leaf 4646065166878757124) (.leaf 0))) (.node (.node (.leaf (-1068005833280211348)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 7358634158360608768) (.leaf 1303246216460566560)) (.node (.leaf (-1113887143772055624)) (.leaf 0))) (.node (.node (.leaf (-554462450716419646)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-5739754069460382666)) (.leaf 0)) sdZero1) sdZero2))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-5996817793534173473)) (.leaf 166981187615229423)) (.node (.leaf (-2537414373701112727)) (.leaf (-629856218382185422)))) (.node (.node (.leaf 5094141971905460994) (.leaf (-171868549733480095))) (.node (.leaf 261030791167976247) (.leaf 0))))
                (.node (.node (.node (.leaf (-1278907072121216968)) (.leaf (-1848286630010033760))) (.node (.leaf 2373710869697696432) (.leaf 0))) (.node (.node (.leaf 1848286630010033760) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-5418329075769228376)) (.leaf 380651851609045348)) (.node (.leaf (-166948321841466312)) (.leaf 0))) (.node (.node (.leaf 118249402794866642) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 5156471231836966482) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf (-642847767842202476)) (.leaf (-319674424994426292))) (.node (.leaf 1965879733767454000) (.leaf 0))) (.node (.node (.leaf 257783564107495776) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 3043219433375765144) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 744448106628687168) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 9812049526561588265) (.leaf (-5285695068056866962))) (.node (.leaf 6280163331551440142) (.leaf 152667020986272548))) (.node (.node (.leaf (-11834360468805962954)) (.leaf 1708572682429359672)) (.node (.leaf 123885328023060672) (.leaf 0))))
                (.node (.node (.node (.leaf 4421767899202675798) (.leaf 44650986706868628)) (.node (.leaf 20529884481274665884) (.leaf 0))) (.node (.node (.leaf (-605170308669378028)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 10537255978757489030) (.leaf (-269149078440534988))) (.node (.leaf 16560603957295555308) (.leaf 0))) (.node (.node (.leaf 1017188404307073858) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-1818801825903303114)) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf 7317426839512770542) (.leaf 86350643728494604)) (.node (.leaf 12365970780126432232) (.leaf 0))) (.node (.node (.leaf (-894428922440703092)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 572472469470357832) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 1899056041459706744) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-6728178042527063271)) (.leaf (-315982589778321262))) (.node (.leaf (-520031208178979684)) (.leaf 0))) (.node (.node (.leaf 5060447810397954972) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 154988422429456290) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-1699552401508816392)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf (-253062110128984854)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4))))
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 3504123898687008144) (.leaf (-6560891470824620356))) (.node (.leaf 9694971086835834228) (.leaf 491203868884910658))) (.node (.node (.leaf (-6531008519410603242)) (.leaf 1308821485694158838)) (.node (.leaf 420334960411583082) (.leaf 0))))
                (.node (.node (.node (.leaf 11657147964454186832) (.leaf (-857112865677559872))) (.node (.leaf 25673577638325367344) (.leaf 0))) (.node (.node (.leaf 919894188545436384) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 7340037230844759606) (.leaf (-1116915679879248480))) (.node (.leaf 2349170390795455160) (.leaf 0))) (.node (.node (.leaf 1419924231062595210) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-5166873694057849514)) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf 368748990271230854) (.leaf 319674424994426292)) (.node (.leaf (-1448668276526443856)) (.leaf 0))) (.node (.node (.leaf (-257783564107495776)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-2274806962587639064)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-1778871021110707456)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-1568913746739029446)) (.leaf 123781721773861032)) (.node (.leaf (-5182517049816809876)) (.leaf 0))) (.node (.node (.leaf 890461980945996) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-3549130202919518228)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-3155286330895128152)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf (-4633167283708897946)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4)))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 9911823889255470700) (.leaf (-509852630865070100))) (.node (.leaf (-686309260070686582)) (.leaf 0))) (.node (.node (.leaf (-19272030829980801404)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-2939593892339308226)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-1168558972020898322)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf (-275959874152840540)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-1049657747400313968)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4)
            sdZero5)))))

/-- Verification check for `specDual_d5_i0`. -/
theorem specDual_d5_i0_ok : checkSmallSpecDual 5 8 0 specDual_d5_i0 = true := by
  decide +kernel

/-- Interior spectral dual witness for order `5`, width `8`, and spin index `2`. -/
def specDual_d5_i2 : Vec 10 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node sdZero1 (.node (.leaf (-1551223329419914730)) (.leaf 0))) (.node (.node (.leaf 3007997207647543664) (.leaf (-132943567081417582))) (.node (.leaf 11472518124908810) (.leaf 27021597764222976))))
                (.node (.node (.node (.leaf (-2693267018753648529)) (.leaf 135107988821114880)) (.node (.leaf 3567833916194153641) (.leaf (-137272410560812178)))) (.node (.node (.leaf (-109998530831599962)) (.leaf 0)) (.node (.leaf (-135107988821114880)) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf 244292316536822143) (.leaf (-410731211449307023))) (.node (.leaf (-68506509937197793)) (.leaf (-135107988821114880)))) (.node (.node (.leaf 3342277728058236760) (.leaf (-27021597764222976))) (.node (.leaf 65000747795394738) (.leaf 366733495388962244))))
                (.node (.node (.node (.leaf (-4350505374275054272)) (.leaf 116879521584143392)) (.node (.leaf 3721614027463842966) (.leaf (-130604389193744384)))) (.node (.node (.leaf (-4134014074753657403)) (.leaf (-54043195528445952))) (.node (.leaf 54043195528445952) (.leaf 0))))))
            (.node
              (.node
                (.node (.node (.node (.leaf (-8193339299610549148)) (.leaf 2188590889616954316)) (.node (.leaf (-621614182893453955)) (.leaf 146065541088063666))) (.node (.node (.leaf 480511528206952245) (.leaf 116879521584143392)) (.node (.leaf 1256471187404783257) (.leaf 1711768414702690894))))
                (.node (.node (.node (.leaf (-3507217608405886500)) (.leaf (-54043195528445952))) (.node (.leaf (-3353661861585243182)) (.leaf 358823524072059368))) (.node (.node (.leaf (-1393760422099062659)) (.leaf 97128838789943118)) (.node (.leaf (-189151184349560832)) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf (-5992649456394508246)) (.leaf (-1539188448506937424))) (.node (.leaf (-742861588505288031)) (.leaf 108086391056891904))) (.node (.node (.leaf (-2594932929310406224)) (.leaf 99293260529640416)) (.node (.leaf 81064793292668928) (.leaf 0))))
                (.node (.node (.node (.leaf 1795112398263489884) (.leaf 162129586585337856)) (.node (.leaf (-56207617268143250)) (.leaf 0))) (.node (.node (.leaf 1746447503936286387) (.leaf 0)) sdZero1)))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 10781884496657739486) (.leaf (-6847947753935015470))) (.node (.leaf (-3701595545524373729)) (.leaf 54043195528445952))) (.node (.node (.leaf 22162157863200822) (.leaf 137272410560812178)) (.node (.leaf 2502959910643450599) (.leaf (-109319913566471239)))))
                (.node (.node (.node (.leaf (-7710305647386157904)) (.leaf 29186019503920274)) (.node (.leaf 30592462958836738) (.leaf 1165914364772807778))) (.node (.node (.leaf (-2753344837836075509)) (.leaf 3657946893351879352)) (.node (.leaf 108086391056891904) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf (-1759404277698514242)) (.leaf 7764479230824737586)) (.node (.leaf 1373096022829972172) (.leaf 0))) (.node (.node (.leaf (-89725967230521289)) (.leaf 74571528073577034)) (.node (.leaf (-108086391056891904)) (.leaf 0))))
                (.node (.node (.node (.leaf (-4339942807677097386)) (.leaf 180817803325832553)) (.node (.leaf 308011093081890960) (.leaf 0))) (.node (.node (.leaf 1362614271970674308) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf (-1890220141295302885)) (.leaf (-3381836126878802337))) (.node (.leaf 364070925173552062) (.leaf (-54043195528445952)))) (.node (.node (.leaf 4249725959527886952) (.leaf 195683662121231876)) (.node (.leaf (-27021597764222976)) (.leaf 0))))
                (.node (.node (.node (.leaf 1015199320566160166) (.leaf (-189151184349560832))) (.node (.leaf (-1164545734561426952)) (.leaf 0))) (.node (.node (.leaf 2005273014055947638) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-1955169683569541683)) (.leaf 215848476178722895)) (.node (.leaf (-2022378681023881308)) (.leaf 0))) (.node (.node (.leaf (-4047146309124446529)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-1181589644735596843)) (.leaf 0)) sdZero1) sdZero2)))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 1) (.leaf (-3027578949328697140))) (.node (.leaf 9214198392103980979) (.leaf (-351280770934898688)))) (.node (.node (.leaf (-837392811990157306)) (.leaf 5386532114254193432)) (.node (.leaf 49030459093833446) (.leaf (-324259173170675712)))))
                (.node (.node (.node (.leaf (-1596032880277625765)) (.leaf (-3862252161738189306))) (.node (.leaf 227726469059563265) (.leaf 540431955284459520))) (.node (.node (.leaf (-1059594449145033950)) (.leaf (-2362618362494738698))) (.node (.leaf 135107988821114880) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf (-2698707752601231934)) (.leaf (-958080715777885610))) (.node (.leaf (-265535081183814066)) (.leaf (-243194379878006784)))) (.node (.node (.leaf (-3077912713299988238)) (.leaf 724196380796301242)) (.node (.leaf 108086391056891904) (.leaf 0))))
                (.node (.node (.node (.leaf (-584315880745425360)) (.leaf 362142092185964328)) (.node (.leaf 162129586585337856) (.leaf 0))) (.node (.node (.leaf 346028748380180798) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf 5366756307347007213) (.leaf 7856730076922224282)) (.node (.leaf (-2155486368840903243)) (.leaf (-459367161991790592)))) (.node (.node (.leaf 2514519578930773292) (.leaf 973304340965791638)) (.node (.leaf (-286464057731014512)) (.leaf 0))))
                (.node (.node (.node (.leaf 6212251846024310437) (.leaf 145881506496553104)) (.node (.leaf 2694992643039321289) (.leaf 0))) (.node (.node (.leaf 6165692723280407706) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 5794046424249640048) (.leaf 108086391056891904)) (.node (.leaf (-390410690740563514)) (.leaf 0))) (.node (.node (.leaf (-1029036072705585522)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-13400454919842849808)) (.leaf 0)) sdZero1) sdZero2))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 4660616865864728938) (.leaf 108086391056891904)) (.node (.leaf 5960428811203952734) (.leaf 54043195528445952))) (.node (.node (.leaf 5715844427691065060) (.leaf 643131587503632312)) (.node (.leaf (-183764425511841720)) (.leaf 0))))
                (.node (.node (.node (.leaf (-1748300160925714772)) (.leaf 178377666674122608)) (.node (.leaf (-330933911264350796)) (.leaf 0))) (.node (.node (.leaf (-994634898297159638)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 2855445851836541890) (.leaf (-54043195528445952))) (.node (.leaf 2234186274507933700) (.leaf 0))) (.node (.node (.leaf (-3203594655152899196)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-544493334521350734)) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf 11536395820103742822) (.leaf 135107988821114880)) (.node (.leaf (-1373383609579176026)) (.leaf 0))) (.node (.node (.leaf 1773529408534715810) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 2083243351193549648) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 4631643424299765284) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))))
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-1315073003621960326)) (.leaf 22952225186034773556)) (.node (.leaf (-9230647757007092720)) (.leaf (-675539944105574400)))) (.node (.node (.leaf (-2885826481123055098)) (.leaf (-13772966115689377158))) (.node (.leaf 140582551234461408) (.leaf 0))))
                (.node (.node (.node (.leaf 6483653746898359662) (.leaf 409453998461812538)) (.node (.leaf 692314845648123648) (.leaf 837669530690912256))) (.node (.node (.leaf (-1747455969117095322)) (.leaf 5275037340739336520)) (.node (.leaf 648518346341351424) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf 3497633332416132450) (.leaf (-3127751801594411044))) (.node (.leaf 1670742534724752144) (.leaf 1486187877032263680))) (.node (.node (.leaf (-1560373912464138210)) (.leaf (-3447639781842593034))) sdZero1))
                (.node (.node (.node (.leaf 4554835184447114986) (.leaf 54218802679700790)) (.node (.leaf (-2519361190242357456)) (.leaf 0))) (.node (.node (.leaf 532478573917835890) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf (-9377581609175298004)) (.leaf (-3743104280109187088))) (.node (.leaf (-86627159281642872)) (.leaf (-405323966463344640)))) (.node (.node (.leaf (-3764404931279895592)) (.leaf 2227071355795486760)) sdZero1))
                (.node (.node (.node (.leaf (-234672418680840148)) (.leaf (-216172782113783808))) (.node (.leaf (-1448919583046366976)) (.leaf 0))) (.node (.node (.leaf (-1298709577524789632)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 4061935749607907812) (.leaf 800050022402505888)) (.node (.leaf (-1254293836283459616)) (.leaf 0))) (.node (.node (.leaf (-931095173568881076)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-3592040182633766504)) (.leaf 0)) sdZero1) sdZero2))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 7238173326483919940) (.leaf (-18943592713050652396))) (.node (.leaf 1854506960236593864) (.leaf 459367161991790592))) (.node (.node (.leaf (-3933243972411739860)) (.leaf (-1026645107889218252))) (.node (.leaf 421747653703384224) (.leaf 0))))
                (.node (.node (.node (.leaf (-8243000221366943348)) (.leaf (-1297036692682702848))) (.node (.leaf 659643078319299312) (.leaf 0))) (.node (.node (.leaf (-435516914838891880)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-97428838474642868)) (.leaf 216172782113783808)) (.node (.leaf 794926674291669024) (.leaf 0))) (.node (.node (.leaf (-1306560867644164696)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-207999751346361152)) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf 1256836920695615376) (.leaf (-729583139634020352))) (.node (.leaf 670328792419110120) (.leaf 0))) (.node (.node (.leaf (-9347886821025189824)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-6937938081061195088)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 1830783782915834000) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 4444366045051630120) (.leaf (-13499630822412447940))) (.node (.leaf 24897764594006837464) (.leaf (-27021597764222976)))) (.node (.node (.leaf (-15588077856258252132)) (.leaf 335208297997368780)) (.node (.leaf (-281165102468922816)) (.leaf 0))))
                (.node (.node (.node (.leaf 1821898749368383840) (.leaf (-1297036692682702848))) (.node (.leaf (-389251493525814720)) (.leaf 0))) (.node (.node (.leaf 2076861350273909408) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 1081141769222115776) (.leaf (-648518346341351424))) sdZero1) (.node (.node (.leaf (-544172147549676572)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 867794425728587568) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf (-3488957502681105888)) (.leaf 951230484161150688)) (.node (.leaf (-562330204937845632)) (.leaf 0))) (.node (.node (.leaf 3461934635572965652) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 471853816096773956) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 4308766302991677824) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-12997612375157510384)) (.leaf (-1297036692682702848))) (.node (.leaf 5384704196157521904) (.leaf 0))) (.node (.node (.leaf (-7139768915071459336)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 18572685264213670764) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 4180173736066735084) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf 3087612655864909776) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-26377673224528073730)) (.leaf (-4163082127202886624))) (.node (.leaf 4543882219580539768) (.leaf 540431955284459520))) (.node (.node (.leaf (-24043142653352971848)) (.leaf (-256705178760118272))) (.node (.leaf (-7903544296989550096)) (.leaf (-256705178760118272)))))
                (.node (.node (.node (.leaf 59678438629817382188) (.leaf (-11061171405308150016))) (.node (.leaf 33478413245182402592) (.leaf (-270215977642229760)))) (.node (.node (.leaf 10228625222728074624) (.leaf (-1080863910568919040))) (.node (.leaf (-540431955284459520)) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf (-16637969574358531832)) (.leaf (-10439674656731021568))) (.node (.leaf (-27658200379260510880)) (.leaf 567453553048682496))) (.node (.node (.leaf 6714763870471558752) (.leaf 6671318585467296192)) (.node (.leaf 810647932926689280) (.leaf 0))))
                (.node (.node (.node (.leaf 1127764663807402912) (.leaf 1026820715040473088)) (.node (.leaf (-108086391056891904)) (.leaf 0))) (.node (.node (.leaf (-1026820715040473088)) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf 5596354397773158884) (.leaf 16175747427399069560)) (.node (.leaf 2648331241850619164) (.leaf (-135107988821114880)))) (.node (.node (.leaf (-11429051470634343104)) (.leaf 1368293807631835144)) (.node (.leaf (-156742827747618744)) (.leaf 0))))
                (.node (.node (.node (.leaf (-32131206030843263052)) (.leaf 3167703929432454048)) (.node (.leaf (-39865220448314306804)) (.leaf 0))) (.node (.node (.leaf (-2605373724494608416)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-2832671431420836736)) (.leaf (-594475150812905472))) (.node (.leaf 28181822710191909352) (.leaf 0))) (.node (.node (.leaf 183852229087469136) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 19130140638375425392) (.leaf 0)) sdZero1) sdZero2))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 11083822441184709086) (.leaf (-2405888040347746440))) (.node (.leaf 7996319092912862600) (.leaf 162129586585337856))) (.node (.node (.leaf (-17393724218808211048)) (.leaf 3032508137035711752)) (.node (.leaf (-653905105179070536)) (.leaf 0))))
                (.node (.node (.node (.leaf (-5355355263622606692)) (.leaf 9731638552447877664)) (.node (.leaf (-6889190292936691440)) (.leaf 0))) (.node (.node (.leaf (-9731638552447877664)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 17602010830877036416) (.leaf (-734706487744857216))) (.node (.leaf 3842828728717941232) (.leaf 0))) (.node (.node (.leaf (-195152568216671856)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-12906623391590878976)) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf 11645638135019188416) (.leaf 302712137819799264)) (.node (.leaf 4192294390123768128) (.leaf 0))) (.node (.node (.leaf (-302712137819799264)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-6968313885350887520)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 5461618317234190560) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-21980218609886710622)) (.leaf 12510090988354516976)) (.node (.leaf (-47265165113809911020)) (.leaf 162129586585337856))) (.node (.node (.leaf 9679153597747817688) (.leaf 4384729471730016976)) (.node (.leaf 1107885508333142016) (.leaf 0))))
                (.node (.node (.node (.leaf (-56345852381466037928)) (.leaf 1967453288677440384)) (.node (.leaf (-71329327266829259732)) (.leaf 0))) (.node (.node (.leaf (-842792878801749120)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-22189890247771365184)) (.leaf 735057702047366880)) (.node (.leaf (-41403927181784613224)) (.leaf 0))) (.node (.node (.leaf 2314137532955266704) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-7650103826138289040)) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf (-10633731343548643172)) (.leaf 951230484161150688)) (.node (.leaf (-36238144768482216696)) (.leaf 0))) (.node (.node (.leaf 2844147184866797664) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-14637152021352485296)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-18934315235503510344)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 12361720449541105994) (.leaf 54043195528445952)) (.node (.leaf (-1026820715040473088)) (.leaf 0))) (.node (.node (.leaf (-18842819409005832856)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-3777150497517896756)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 3367509036247348608) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf 4251726253723649820) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4))))
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-10792205711253919300)) (.leaf 31502349377826769296)) (.node (.leaf (-45037853608243926600)) (.leaf 216172782113783808))) (.node (.node (.leaf (-22322275145953883552)) (.leaf (-983726644338720144))) (.node (.leaf 594475150812905472) (.leaf 0))))
                (.node (.node (.node (.leaf (-98842083269310282552)) (.leaf 1837468647967162368)) (.node (.leaf (-129426383520621207336)) (.leaf 0))) (.node (.node (.leaf (-2962129057842853632)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-18733397436181710336)) (.leaf 86539355706015456)) (.node (.leaf (-1555678399201253264)) (.leaf 0))) (.node (.node (.leaf (-713686273847745264)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 18926918463169828640) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf (-14076628995239507564)) (.leaf (-302712137819799264))) (.node (.leaf (-5927883241580943264)) (.leaf 0))) (.node (.node (.leaf 302712137819799264) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 6527214146609356368) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-1990440614319840288)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 1019607432915743300) (.leaf 0)) (.node (.leaf 7618445130582473248) (.leaf 0))) (.node (.node (.leaf (-1124660409875691264)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 4802321905982460928) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-785226488646614976)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf (-1107113501185070556)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4)))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 3764605089368635540) (.leaf 243194379878006784)) (.node (.leaf (-1486187877032263680)) (.leaf 0))) (.node (.node (.leaf 39042888063928595856) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-21317559031635164456)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 4412261198901677504) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf 3115224506218974656) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 6230449012437949312) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4)
            sdZero5)))))

/-- Verification check for `specDual_d5_i2`. -/
theorem specDual_d5_i2_ok : checkSmallSpecDual 5 8 2 specDual_d5_i2 = true := by
  decide +kernel

/-- Interior spectral dual witness for order `5`, width `8`, and spin index `3`. -/
def specDual_d5_i3 : Vec 10 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node sdZero1 (.node (.leaf (-32400152899776843302)) (.leaf 0))) (.node (.node (.leaf 51099158587412694584) (.leaf (-40532396646334464))) (.node (.leaf (-13620082418848323092)) (.leaf (-40532396646334464)))))
                (.node (.node (.node (.leaf 875353686759380032) (.leaf 54043195528445952)) (.node (.leaf 130232770905988746456) (.leaf (-81064793292668928)))) (.node (.node (.leaf (-27186121642168200232)) (.leaf 0)) (.node (.leaf 27021597764222976) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf (-192712161456118975767)) (.leaf 113496451355291679396)) (.node (.leaf (-38188761334546696525)) (.leaf 0))) (.node (.node (.leaf 39557940006935033900) (.leaf 81064793292668928)) (.node (.leaf 0) (.leaf 7284373808278276267))))
                (.node (.node (.node (.leaf (-123351438019662476771)) (.leaf 0)) (.node (.leaf (-10097900923214763858)) (.leaf 0))) (.node (.node (.leaf (-107167956069872772832)) (.leaf (-27021597764222976))) (.node (.leaf 324259173170675712) (.leaf 0))))))
            (.node
              (.node
                (.node (.node (.node (.leaf 85041210644320658628) (.leaf (-67754871933965727139))) (.node (.leaf (-6078951948471647726)) (.leaf 162129586585337856))) (.node (.node (.leaf 23870405107305711099) (.leaf (-108086391056891904))) (.node (.leaf 33950475333937347771) (.leaf 15763252562634518091))))
                (.node (.node (.node (.leaf (-200794163699568387494)) (.leaf (-54043195528445952))) (.node (.leaf (-18249112827407465611)) (.leaf 190385549783372968))) (.node (.node (.leaf (-45972990395111550427)) (.leaf (-108086391056891904))) (.node (.leaf 54043195528445952) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf (-162094619659934009813)) (.leaf (-141399829181811677908))) (.node (.leaf 56034765110421012004) (.leaf 189151184349560832))) (.node (.node (.leaf 118406229679453411421) (.leaf (-135107988821114880))) (.node (.leaf (-108086391056891904)) (.leaf 0))))
                (.node (.node (.node (.leaf 62505671091585104401) (.leaf 189151184349560832)) (.node (.leaf (-54043195528445952)) (.leaf 0))) (.node (.node (.leaf 54289332080229209511) (.leaf 0)) sdZero1)))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 1) (.leaf (-122145672198988000462))) (.node (.leaf 113967925665693543221) (.leaf 27021597764222976))) (.node (.node (.leaf (-20684954125787039367)) (.leaf 162129586585337856)) (.node (.leaf 43027732920062468640) (.leaf 9049418220989454652))))
                (.node (.node (.node (.leaf (-232532338007523446040)) (.leaf 135107988821114880)) (.node (.leaf 24318765830280065705) (.leaf (-5028003174075835752)))) (.node (.node (.leaf (-102140867458615762644)) (.leaf 360052724987000912068)) (.node (.leaf 108086391056891904) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf (-83040512366227753567)) (.leaf 220923386436964079046)) (.node (.leaf 57435360963012273636) (.leaf (-27021597764222976)))) (.node (.node (.leaf (-40244660067674887538)) (.leaf 54043195528445952)) (.node (.leaf (-162129586585337856)) (.leaf 0))))
                (.node (.node (.node (.leaf (-103433716152396215334)) (.leaf 27021597764222976)) (.node (.leaf 1217206264823846056) (.leaf 0))) (.node (.node (.leaf 24047872978322381199) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf 132449874247460356286) (.leaf (-180786750493204236788))) (.node (.leaf 44298009032403576929) (.leaf 0))) (.node (.node (.leaf 104585873246867984036) (.leaf 1494211252352042564)) (.node (.leaf 270215977642229760) (.leaf 0))))
                (.node (.node (.node (.leaf (-287066340181571752255)) (.leaf (-81064793292668928))) (.node (.leaf (-112309423506204875575)) (.leaf 0))) (.node (.node (.leaf 4666222518028080417) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 120673059407408714538) (.leaf (-54043195528445952))) (.node (.leaf (-91362161071502079228)) (.leaf 0))) (.node (.node (.leaf (-111293299399793425689)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 57821991389469914285) (.leaf 0)) sdZero1) sdZero2)))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 478474868275116023736) (.leaf 246664925326021755842)) (.node (.leaf 79952645062424654788) (.leaf 54043195528445952))) (.node (.node (.leaf 4267292103913809904) (.leaf (-450208347481947107650))) (.node (.leaf 5973700684464857448) (.leaf 270215977642229760))))
                (.node (.node (.node (.leaf (-32585458171046634492)) (.leaf (-118194986246400369070))) (.node (.leaf 22176064803801930828) (.leaf (-81064793292668928)))) (.node (.node (.leaf (-5489876460142896248)) (.leaf 12387269948477720270)) (.node (.leaf 459367161991790592) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf (-48755714032290284016)) (.leaf (-231219201673050690052))) (.node (.leaf (-13939491472396519700)) (.leaf 0))) (.node (.node (.leaf (-51228154786673939260)) (.leaf (-1988623387427835012))) (.node (.leaf 945755921747804160) (.leaf 0))))
                (.node (.node (.node (.leaf (-22230543686312892200)) (.leaf (-3703096301436408))) (.node (.leaf 459367161991790592) (.leaf 0))) (.node (.node (.leaf 1685063510769488232) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf 323042602759321072246) (.leaf (-614155193718347862148))) (.node (.leaf 8868423530142674160) (.leaf (-351280770934898688)))) (.node (.node (.leaf 45442467002227361238) (.leaf (-4071137963423722372))) (.node (.leaf (-380153916849839868)) (.leaf 0))))
                (.node (.node (.node (.leaf 94847190694241535994) (.leaf 675539944105574400)) (.node (.leaf 67319518819505676872) (.leaf 0))) (.node (.node (.leaf 47810593578215708106) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 176854954111959391672) (.leaf 189151184349560832)) (.node (.leaf (-27468964849684918496)) (.leaf 0))) (.node (.node (.leaf (-91467597803233856276)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-322313107039317113548)) (.leaf 0)) sdZero1) sdZero2))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 146116386965523278204) (.leaf (-640792049040419472512))) (.node (.leaf 74967846936783635660) (.leaf 0))) (.node (.node (.leaf (-49581379244554059876)) (.leaf (-3697155873742943184))) (.node (.leaf 652221442642787832) (.leaf 0))))
                (.node (.node (.node (.leaf (-30566126102296606692)) (.leaf (-275153439377478304))) (.node (.leaf (-21058939508199899820)) (.leaf 0))) (.node (.node (.leaf (-325343064521654480)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 202811152820618051976) (.leaf (-918734323983581184))) (.node (.leaf 38100376644548258588) (.leaf 0))) (.node (.node (.leaf (-95173586064026214640)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-133791117337740373092)) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf 9315878550271673288) (.leaf 243194379878006784)) (.node (.leaf (-11798883722731638196)) (.leaf 0))) (.node (.node (.leaf (-10997293808067361492)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 62473568059505599180) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-69264242216874157832)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))))
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-544245150590876015988)) (.leaf 639294496025656486692)) (.node (.leaf (-590948276541072120420)) (.leaf (-999799117276250112)))) (.node (.node (.leaf (-436905167899322438428)) (.leaf (-574088991303039806500))) (.node (.leaf 2988422504704085128) (.leaf 2377900603251621888))))
                (.node (.node (.node (.leaf 218454606671288378440) (.leaf 73983351922937020720)) (.node (.leaf 16848436752221779592) (.leaf (-756604737398243328)))) (.node (.node (.leaf (-124552223573958406688)) (.leaf 7431208268720606432)) (.node (.leaf (-135107988821114880)) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf 106792724272106228116) (.leaf (-20604392584127315992))) (.node (.leaf 31525887942552130084) (.leaf 0))) (.node (.node (.leaf (-42898895216825123984)) (.leaf 22972733404789186088)) (.node (.leaf (-108086391056891904)) (.leaf 0))))
                (.node (.node (.node (.leaf 166345866638827967880) (.leaf 466773354594663408)) (.node (.leaf (-33454913489999364536)) (.leaf 0))) (.node (.node (.leaf 52968111558529574352) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf (-60978405715498574376)) (.leaf (-57664290118287432752))) (.node (.leaf (-5162493980180044568)) (.leaf 135107988821114880))) (.node (.node (.leaf (-39071185611888831384)) (.leaf 447157949433313248)) sdZero1))
                (.node (.node (.node (.leaf 143345600665998487792) (.leaf (-5647648374502246000))) (.node (.leaf (-21687905924664960584)) (.leaf 0))) (.node (.node (.leaf (-19403400773711115280)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 65122504609691508152) (.leaf 5343139048272564464)) (.node (.leaf (-19023742593131551168)) (.leaf 0))) (.node (.node (.leaf (-34347154175692471768)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-67939920566632862816)) (.leaf 0)) sdZero1) sdZero2))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 270751417549692067404) (.leaf (-351556797392009268516))) (.node (.leaf 32805777960941107044) (.leaf (-27021597764222976)))) (.node (.node (.leaf (-28939541885080692420)) (.leaf 22466729239871822372)) (.node (.leaf 8424835558827795864) (.leaf 0))))
                (.node (.node (.node (.leaf (-83482661536744043872)) (.leaf 1405123083739594752)) (.node (.leaf 10274647861133079592) (.leaf 0))) (.node (.node (.leaf (-56360623664263191984)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-19505056676503136788)) (.leaf 0)) (.node (.leaf 22314957317694243644) (.leaf 0))) (.node (.node (.leaf 29410157800129455232) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 14858802571850007008) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf (-12367692730535229048)) (.leaf 567453553048682496)) (.node (.leaf 6905454256862248528) (.leaf 0))) (.node (.node (.leaf (-158506119545475954680)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 8607033635806263024) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-61338305695789310528)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 253766020393372161956) (.leaf (-289212833974315691720))) (.node (.leaf 361364902235506440016) (.leaf (-1026820715040473088)))) (.node (.node (.leaf (-116381450517567749040)) (.leaf 4167497882859398984)) (.node (.leaf (-5544499445180602640)) (.leaf 0))))
                (.node (.node (.node (.leaf 198336948840166252280) (.leaf (-54043195528445952))) (.node (.leaf (-5328326663066818832)) (.leaf 0))) (.node (.node (.leaf 27713978114312958560) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 97855576326362943392) (.leaf 2918332558536081408)) sdZero1) (.node (.node (.leaf (-58150075463915773384)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 85662290901677796064) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf 74966095105085246336) (.leaf 3728980491462770688)) (.node (.leaf (-9403784905508883680)) (.leaf 0))) (.node (.node (.leaf 61222399154385239496) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 21245359935384989336) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 144287690132352881216) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-111812851983708197876)) (.leaf (-27021597764222976))) (.node (.leaf 70765409344025573704) (.leaf 0))) (.node (.node (.leaf (-13157524314910102056)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 170669721410884699728) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 54150130135642026152) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf 43719641337810234320) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-49380704919877151196)) (.leaf (-84027245344428926288))) (.node (.leaf 88348903174801619368) (.leaf (-135107988821114880)))) (.node (.node (.leaf (-655301444191579460480)) (.leaf 13510798882111488)) (.node (.leaf 9702222052647113984) (.leaf 13510798882111488))))
                (.node (.node (.node (.leaf 42913046433610153848) (.leaf (-127373566865127000208))) (.node (.leaf 107744131355950613968) (.leaf (-189151184349560832)))) (.node (.node (.leaf 116257546377001571952) (.leaf 783626335162466304)) (.node (.leaf 216172782113783808) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf 80017382895499044536) (.leaf (-50003643935947067152))) (.node (.leaf (-82859347183083113104)) (.leaf (-108086391056891904)))) (.node (.node (.leaf 9398847443773635168) (.leaf 4699423721886817600)) sdZero1))
                (.node (.node (.node (.leaf 119402634938797607392) (.leaf (-486388759756013568))) (.node (.leaf 405323966463344640) (.leaf 0))) (.node (.node (.leaf 486388759756013568) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf 18183408716051556672) (.leaf 279184588058763381820)) (.node (.leaf (-181518612421877568292)) (.leaf (-1107885508333142016)))) (.node (.node (.leaf (-210678635262524778960)) (.leaf (-18369669602338045132))) (.node (.leaf 215555599396877740) (.leaf 0))))
                (.node (.node (.node (.leaf (-200768879535550666560)) (.leaf 17365550206043452544)) (.node (.leaf (-208933381113742893248)) (.leaf 0))) (.node (.node (.leaf (-6276551315682247264)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-165882420185934235032)) (.leaf (-405323966463344640))) (.node (.leaf 281816522630502209360) (.leaf 0))) (.node (.node (.leaf 5243558773472713496) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 105013732071493229464) (.leaf 0)) sdZero1) sdZero2))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 323295674306697690240) (.leaf (-6143912057728756656))) (.node (.leaf 347098176571944791424) (.leaf 432345564227567616))) (.node (.node (.leaf (-293538809662391754032)) (.leaf (-6497661559531279616))) (.node (.leaf 513410357520236544) (.leaf 0))))
                (.node (.node (.node (.leaf (-282518051961204761616)) (.leaf 148718832576893747056)) (.node (.leaf (-346466593703116246496)) (.leaf 0))) (.node (.node (.leaf (-148718832576893747056)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 5615381110121375152) (.leaf 9892642396132521520)) (.node (.leaf (-48590326434657283040)) (.leaf 0))) (.node (.node (.leaf (-20599635821493168728)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 9325484832736056552) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf 214557695686794636384) (.leaf 6841536137863305488)) (.node (.leaf 14459923045943326336) (.leaf 0))) (.node (.node (.leaf (-3471108168158662288)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-139555002768040680432)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 180636805224453995984) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-400115092575160973594)) (.leaf 241346486644728096544)) (.node (.leaf (-355388351476435014600)) (.leaf 486388759756013568))) (.node (.node (.leaf 525299341357017924216) (.leaf 5524884040019252480)) (.node (.leaf (-945755921747804160)) (.leaf 0))))
                (.node (.node (.node (.leaf 270215977642229760) (.leaf (-2169134013740710896))) (.node (.leaf (-527757557324080778416)) (.leaf 0))) (.node (.node (.leaf 24779477358690689072) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-334780027120622171352)) (.leaf (-1188950301625810944))) (.node (.leaf (-520430446515006998352)) (.leaf 0))) (.node (.node (.leaf 37449306939148760456) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-91842302844041208408)) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf (-5253543810404608854)) (.leaf 6193017791521954064)) (.node (.leaf (-179634325026224507896)) (.leaf 0))) (.node (.node (.leaf 57244466654884300584) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-153392704587234290504)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-45195805485622770344)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 77389815814083112394) (.leaf 1053842312804696064)) (.node (.leaf 1080863910568919040) (.leaf 0))) (.node (.node (.leaf (-285976196501151469128)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-130238993761176661688)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-73939612931506019488)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf (-130941739912384159446)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4))))
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-315454681430252344150)) (.leaf 371989801281105720864)) (.node (.leaf 105065625125775591248) (.leaf (-1053842312804696064)))) (.node (.node (.leaf 193929219290476851656) (.leaf 40980630130004929376)) (.node (.leaf (-108086391056891904)) (.leaf 0))))
                (.node (.node (.node (.leaf (-682368175514430906112)) (.leaf (-764010930001116144))) (.node (.leaf (-1384036685206431634016)) (.leaf 0))) (.node (.node (.leaf (-21413986850721294416)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-390668057863668641488)) (.leaf 216172782113783808)) (.node (.leaf (-159533473208323449168)) (.leaf 0))) (.node (.node (.leaf (-10822486009020411928)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 309654227267496509896) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf (-147029031706151168010)) (.leaf (-6841536137863305488))) (.node (.leaf (-185784504849298918464)) (.leaf 0))) (.node (.node (.leaf 3471108168158662288) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 78279282715733179024) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 162012358382257188272) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-34001447932687177962)) (.leaf (-6740855939409286400))) (.node (.leaf (-58653348034279160224)) (.leaf 0))) (.node (.node (.leaf (-18807569811017767360)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 160566401120175866432) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 53741548454783577408) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf 121832674326022922646) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4)))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-422301232096215865428)) (.leaf 405323966463344640)) sdZero1) (.node (.node (.leaf 1024985529532022394160) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 339985075030079596408) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 46797915405892737504) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf 46635785819307399648) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 93703917202842366912) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4)
            sdZero5)))))

/-- Verification check for `specDual_d5_i3`. -/
theorem specDual_d5_i3_ok : checkSmallSpecDual 5 8 3 specDual_d5_i3 = true := by
  decide +kernel

/-- Interior spectral dual witness for order `5`, width `8`, and spin index `4`. -/
def specDual_d5_i4 : Vec 10 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node sdZero1 (.node (.leaf (-3360783831223012677)) (.leaf 0))) (.node (.node (.leaf 3659437128555653166) (.leaf 135107988821114880)) (.node (.leaf (-3332346511532601948)) (.leaf 135107988821114880))))
                (.node (.node (.node (.leaf (-4751577803186696560)) (.leaf 65302194596872192)) (.node (.leaf 8596981929530573732) (.leaf 65302194596872192))) (.node (.node (.leaf (-6412491443932456120)) (.leaf 0)) (.node (.leaf 382805968326492160) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf (-2054303058527946167)) (.leaf 20913599738048797542)) (.node (.leaf (-2811299238895821719)) (.leaf 130604389193744384))) (.node (.node (.leaf (-2829216938298931454)) (.leaf (-135107988821114880))) (.node (.leaf (-135107988821114880)) (.leaf 524140648361130535))))
                (.node (.node (.node (.leaf (-9303408693375191737)) (.leaf 81064793292668928)) (.node (.leaf 8108842482355524758) (.leaf 81064793292668928))) (.node (.node (.leaf 575166966772783904) (.leaf 81064793292668928)) (.node (.leaf 103582791429521408) (.leaf 0))))))
            (.node
              (.node
                (.node (.node (.node (.leaf 1) (.leaf (-8976471728769576894))) (.node (.leaf 6518803581109043694) (.leaf 189151184349560832))) (.node (.node (.leaf 534196671959564470) (.leaf 135107988821114880)) (.node (.leaf 1672245913592823413) (.leaf 6275684080365622189))))
                (.node (.node (.node (.leaf (-14138541489069076745)) (.leaf 195906583790616576)) (.node (.leaf 880488999085658590) (.leaf 991819882597357736))) (.node (.node (.leaf (-2591119080659029752)) (.leaf (-150870587516911616))) (.node (.leaf (-376050568885436416)) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf (-3259979803018866890)) (.leaf 2646921005092327260)) (.node (.leaf (-3829296862138596228)) (.leaf (-54043195528445952)))) (.node (.node (.leaf (-6264705393155673177)) (.leaf 108086391056891904)) (.node (.leaf (-4503599627370496)) (.leaf 0))))
                (.node (.node (.node (.leaf 13289915175032051302) (.leaf (-103921984257549335))) (.node (.leaf 9346392082768919) (.leaf 0))) (.node (.node (.leaf 12128841753605167169) (.leaf 0)) sdZero1)))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 14188595602355116636) (.leaf (-9201322291195661723))) (.node (.leaf 15122762399121907771) (.leaf (-229683580995895296)))) (.node (.node (.leaf (-4849695770549001626)) (.leaf (-4164406799342569))) (.node (.leaf (-9796488403544121736)) (.leaf 1361976597834814916))))
                (.node (.node (.node (.leaf (-12195288655411690254)) (.leaf 70144987052270615)) (.node (.leaf (-7001390044855547298)) (.leaf (-2974425327953740899)))) (.node (.node (.leaf (-236263456657780524)) (.leaf (-5601912912722890362))) (.node (.leaf 355089243551964808) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf 6568023036445685136) (.leaf 27676670015055821651)) (.node (.leaf (-512128851261142505)) (.leaf (-436849163854938112)))) (.node (.node (.leaf (-15801784393640333020)) (.leaf 70144987052270615)) (.node (.leaf (-247697979505377280)) (.leaf 0))))
                (.node (.node (.node (.leaf 3131362057561147432) (.leaf (-69805794224242688))) (.node (.leaf (-18014398509481984)) (.leaf 0))) (.node (.node (.leaf 10482692003863293598) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf 5082269778861120272) (.leaf 12084690426020192594)) (.node (.leaf (-1813715146699482591)) (.leaf (-90071992547409920)))) (.node (.node (.leaf (-3053439771350363107)) (.leaf 160739332564729104)) (.node (.leaf 304854520640584976) (.leaf 0))))
                (.node (.node (.node (.leaf (-18477391968914118315)) (.leaf (-40515655292085942))) (.node (.leaf (-5348859226301182184)) (.leaf 0))) (.node (.node (.leaf (-7179019941086886932)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 2538302787048311230) (.leaf 243194379878006784)) (.node (.leaf (-4868966506672660527)) (.leaf 0))) (.node (.node (.leaf (-3342968856733623471)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 5833317264030128261) (.leaf 0)) sdZero1) sdZero2)))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 15449139889054919328) (.leaf (-5901927431695044128))) (.node (.leaf (-17812403435271525388)) (.leaf 517913957147607040))) (.node (.node (.leaf (-3378727323813174632)) (.leaf (-38441448016068317796))) (.node (.leaf (-8276099003633920144)) (.leaf 292733975779082240))))
                (.node (.node (.node (.leaf 1138286391208140160) (.leaf 27088637857746233880)) (.node (.leaf (-2503238988371326896)) (.leaf (-671036344478203904)))) (.node (.node (.leaf (-2122522169504522108)) (.leaf (-701171287849188620))) (.node (.leaf (-463870761619161088)) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf (-412091082434637280)) (.leaf 16747871554606243752)) (.node (.leaf 6518866351574424776) (.leaf (-252201579132747776)))) (.node (.node (.leaf 9030586923796044040) (.leaf 4897076982779450352)) (.node (.leaf (-274719577269600256)) (.leaf 0))))
                (.node (.node (.node (.leaf 993899300504754464) (.leaf 1505230240117594280)) (.node (.leaf (-54043195528445952)) (.leaf 0))) (.node (.node (.leaf 1543391089954424112) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf 18998022687094287116) (.leaf (-39431680155794912920))) (.node (.leaf (-4131576094865325672)) (.leaf 616993148949757952))) (.node (.node (.leaf 7205314098475359968) (.leaf (-21490033561003864))) (.node (.leaf 122987443959612144) (.leaf 0))))
                (.node (.node (.node (.leaf (-5524374702130499708)) (.leaf (-22517998136852480))) (.node (.leaf (-10984128985355160020)) (.leaf 0))) (.node (.node (.leaf (-12575282263147287020)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 1016330935383072364) (.leaf 472877960873902080)) (.node (.leaf 11132984643983283724) (.leaf 0))) (.node (.node (.leaf (-91298638171426444)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 2547321310506587300) (.leaf 0)) sdZero1) sdZero2))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 17194304055722335472) (.leaf (-129478489286901760))) (.node (.leaf (-15049074685856105540)) (.leaf (-145241087982698496)))) (.node (.node (.leaf (-9795591147778779700)) (.leaf 1328894727639840560)) (.node (.leaf (-319060446533000840)) (.leaf 0))))
                (.node (.node (.node (.leaf 15815642573432592112) (.leaf (-1026125588030168712))) (.node (.leaf 7741944625240452764) (.leaf 0))) (.node (.node (.leaf (-803077659479509776)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 26089071877413295144) (.leaf (-1342072688956407808))) (.node (.leaf (-5163912479802678476)) (.leaf 0))) (.node (.node (.leaf (-1367124452375681628)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-3766792316463159772)) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf 7634004350948530012) (.leaf 36028797018963968)) (.node (.leaf (-2181393331073827216)) (.leaf 0))) (.node (.node (.leaf (-13743355135568782284)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-1285110761144439700)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 7017889315656853068) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))))
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-28576953302749407144)) (.leaf 21476276074143627216)) (.node (.leaf (-57266957416042633456)) (.leaf (-2630102182384369664)))) (.node (.node (.leaf (-83876079527086819896)) (.leaf (-63291604830170949000))) (.node (.leaf (-674149690084965648)) (.leaf 2202260217784172544))))
                (.node (.node (.node (.leaf 44825442273929709080) (.leaf 9988741185092280752)) (.node (.leaf 5222726409970734816) (.leaf (-9007199254740992)))) (.node (.node (.leaf 19657511801522888264) (.leaf 17827762766260697624)) (.node (.leaf 162824713595642232) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf 3597524465654301832) (.leaf (-11695979343604859872))) (.node (.leaf 3585863816083547536) (.leaf 1360087087465889792))) (.node (.node (.leaf 29196880098026875908) (.leaf (-1055203114946088920))) (.node (.leaf 503012904244886800) (.leaf 0))))
                (.node (.node (.node (.leaf (-21788417316719731156)) (.leaf 90767119557714296)) (.node (.leaf (-2145074224769748952)) (.leaf 0))) (.node (.node (.leaf (-11590148720815989800)) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf 28048539401624496728) (.leaf 14062427078465752624)) (.node (.leaf 292733975779082240) (.leaf 666532744850833408))) (.node (.node (.leaf 14985619304418543788) (.leaf 10823755188640591296)) sdZero1))
                (.node (.node (.node (.leaf (-2789183320163555084)) (.leaf 2222663383010896000)) (.node (.leaf (-1049671550742869808)) (.leaf 0))) (.node (.node (.leaf 12122401148724719504) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-4052422308957972808)) (.leaf (-2477645470184861280))) (.node (.leaf (-2207429492542631520)) (.leaf 0))) (.node (.node (.leaf 15829239893229036800) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 17417322855023885408) (.leaf 0)) sdZero1) sdZero2))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 19525619756864654696) (.leaf 89982319252500607792)) (.node (.leaf 4606095550465737000) (.leaf (-256705178760118272)))) (.node (.node (.leaf 18801933296463110848) (.leaf (-1057288495977002048))) (.node (.leaf 492615450969537056) (.leaf 0))))
                (.node (.node (.node (.leaf 33412347130340629272) (.leaf 2699379268381080096)) (.node (.leaf 1974632565939974480) (.leaf 0))) (.node (.node (.leaf 9291952108715643984) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 13916856249251056424) (.leaf (-2128479532160091616))) (.node (.leaf 1835716104501793480) (.leaf 0))) (.node (.node (.leaf 2591980112739512972) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 1987007342304104060) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf 3082958601270997944) (.leaf 842173130318282752)) (.node (.leaf 704284633455950368) (.leaf 0))) (.node (.node (.leaf 35216696710662726660) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 17536068301084940396) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-9344546584693856088)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-6973591586477523456)) (.leaf 88592545279986562880)) (.node (.leaf (-59584176450853520816)) (.leaf (-1819454249457680384)))) (.node (.node (.leaf 31067635864522639544) (.leaf 6437308055340159984)) (.node (.leaf (-663752236809615904)) (.leaf 0))))
                (.node (.node (.node (.leaf 9536298250247139576) (.leaf 487779013776622320)) (.node (.leaf 2315515883599523424) (.leaf 0))) (.node (.node (.leaf (-16109085331644241184)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-13519740605502824000)) (.leaf 1348299380169931296)) sdZero1) (.node (.node (.leaf 16267884697747704240) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-18422204000399292992)) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf (-13376262537954573408)) (.leaf (-2679974615850989360))) (.node (.leaf (-1569308599476629840)) (.leaf 0))) (.node (.node (.leaf (-6855542824243132264)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-6411305628195466072)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-9402734810545315376)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-10230701695026699728)) (.leaf (-445856363109679104))) (.node (.leaf 5446516137318650864) (.leaf 0))) (.node (.node (.leaf 4476342129008352456) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-12178341509883725848)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 5253617348974382096) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf 21791971719794566656) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 25439696009283997696) (.leaf (-5013837735525539008))) (.node (.leaf 68999896720587233760) (.leaf (-378302368699121664)))) (.node (.node (.leaf (-66995877430468994560)) (.leaf (-646266546527666176))) (.node (.leaf (-4905623717270991680)) (.leaf (-646266546527666176)))))
                (.node (.node (.node (.leaf (-143858781192209243008)) (.leaf (-12778983102050475040))) (.node (.leaf (-59677809943256307920)) (.leaf 445856363109679104))) (.node (.node (.leaf 12738450705404140576) (.leaf 828662331436171264)) (.node (.leaf (-279223176896970752)) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf 45339286197504451216) (.leaf (-149646752279074984))) (.node (.leaf 1731758720591892584) (.leaf 598978750440275968))) (.node (.node (.leaf (-7233720610495217504)) (.leaf (-9428334431166041912))) (.node (.leaf 1784120579449020792) (.leaf 0))))
                (.node (.node (.node (.leaf (-33187100347243259776)) (.leaf (-981784718766768128))) (.node (.leaf 4098275660907151360) (.leaf 0))) (.node (.node (.leaf 981784718766768128) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf (-1277405902263987040)) (.leaf 15270139371117447808)) (.node (.leaf (-2359320202693197520)) (.leaf (-63050394783186944)))) (.node (.node (.leaf (-13224506627594609904)) (.leaf 4659776456549422816)) (.node (.leaf (-517913957147607040)) (.leaf 0))))
                (.node (.node (.node (.leaf (-63999748189284432)) (.leaf (-163852678171490848))) (.node (.leaf 18199725568053022320) (.leaf 0))) (.node (.node (.leaf 1491357151790722656) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 31733203633744653232) (.leaf (-860187528827764736))) (.node (.leaf (-21961584239756613872)) (.leaf 0))) (.node (.node (.leaf 2223720799465960512) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-24323220763238461792)) (.leaf 0)) sdZero1) sdZero2))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-21068151106787734728)) (.leaf (-5665802265039196416))) (.node (.leaf (-142535782791973015280)) (.leaf 324259173170675712))) (.node (.node (.leaf 66732328668428698896) (.leaf 4147423515484250784)) (.node (.leaf (-612489549322387456)) (.leaf 0))))
                (.node (.node (.node (.leaf 28736203610889175504) (.leaf 16491280545265940704)) (.node (.leaf 116763454980649649728) (.leaf 0))) (.node (.node (.leaf (-16491280545265940704)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-52912355247996797488)) (.leaf 1808332217292810368)) (.node (.leaf (-38049012490993190288)) (.leaf 0))) (.node (.node (.leaf 1996817726511282720) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 9088243162151438624) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf (-16757154798733990880)) (.leaf 684547143360315392)) (.node (.leaf 1174727986219455840) (.leaf 0))) (.node (.node (.leaf (-1168155395075111456)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 17773045859239399104) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-33988678932321935296)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 27857115896841833608) (.leaf (-12492142979919372048))) (.node (.leaf (-433196853194768592)) (.leaf 220676381741154304))) (.node (.node (.leaf 82265087012329033280) (.leaf 31522396298567207984)) (.node (.leaf (-366181823837618928)) (.leaf 0))))
                (.node (.node (.node (.leaf 140033776140957421040) (.leaf 660971728768398400)) (.node (.leaf 69298634660500432992) (.leaf 0))) (.node (.node (.leaf (-18014398509481984)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-18994880140927430976)) (.leaf (-1486853552163352160))) (.node (.leaf 24476149571892764176) (.leaf 0))) (.node (.node (.leaf 8021850545285054304) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 58976463865964887424) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf (-39319962525884141304)) (.leaf (-360287970189639680))) (.node (.leaf 4687431175791266096) (.leaf 0))) (.node (.node (.leaf 6437308055340159984) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 39506359090937966464) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-10735720726839731616)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 8020265726738034800) (.leaf 130604389193744384)) (.node (.leaf 85568392920039424) (.leaf 0))) (.node (.node (.leaf 67849221376016581904) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 34307635286200218864) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 23985393477475728064) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf 2519092759194465672) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4))))
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-30235312142980998592)) (.leaf (-15074761495554363488))) (.node (.leaf (-119331434385219163984)) (.leaf (-594475150812905472)))) (.node (.node (.leaf 157238944095087308064) (.leaf 45238460960676290432)) (.node (.leaf (-225179981368524800)) (.leaf 0))))
                (.node (.node (.node (.leaf 251172958821775458176) (.leaf 1528443365264751136)) (.node (.leaf 214822033368216442368) (.leaf 0))) (.node (.node (.leaf (-4183452312503214752)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-20686198972367347104)) (.leaf (-918734323983581184))) (.node (.leaf (-11745436335225319568)) (.leaf 0))) (.node (.node (.leaf 6375647914577581792) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-23730135662509893504)) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf 19343200557303875096) (.leaf (-684547143360315392))) (.node (.leaf 35669680014579130144) (.leaf 0))) (.node (.node (.leaf 1168155395075111456) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 10454084930952831872) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-39700137069275236672)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 4801613230740669368) (.leaf 967216503429592128)) (.node (.leaf 25393701196575057632) (.leaf 0))) (.node (.node (.leaf (-3138617198953259680)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-12819940696737239808)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-7954310869761271616)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf 14839494322139222584) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4)))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-29336014350075651608)) (.leaf (-85568392920039424))) (.node (.leaf (-157625986957967360)) (.leaf 0))) (.node (.node (.leaf 4935573390648876640) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 127576585685858474080) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-5198540882630267856)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf (-3512138692842005120)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-9036329002663557440)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4)
            sdZero5)))))

/-- Verification check for `specDual_d5_i4`. -/
theorem specDual_d5_i4_ok : checkSmallSpecDual 5 8 4 specDual_d5_i4 = true := by
  decide +kernel

/-- Interior spectral dual witness for order `5`, width `8`, and spin index `5`. -/
def specDual_d5_i5 : Vec 10 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node sdZero1 (.node (.leaf (-198657172079518038382)) (.leaf 0))) (.node (.node (.leaf 390505889838689460843) (.leaf 0)) (.node (.leaf (-6808454320346615921)) (.leaf 0))))
                (.node (.node (.node (.leaf (-425812307204712747361)) (.leaf (-27021597764222976))) (.node (.leaf 368978510699944744023) (.leaf (-27021597764222976)))) (.node (.node (.leaf (-13670951836221677794)) (.leaf 0)) (.node (.leaf (-108086391056891904)) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf 1) (.leaf (-184782997123627099464))) (.node (.leaf (-74302786138624394653)) (.leaf (-108086391056891904)))) (.node (.node (.leaf 316234995740543193542) (.leaf 54043195528445952)) (.node (.leaf 297237575406452736) (.leaf (-46134605928550637680)))))
                (.node (.node (.node (.leaf (-560597982629597050967)) (.leaf 81064793292668928)) (.node (.leaf 205689348566951531909) (.leaf 27021597764222976))) (.node (.node (.leaf (-607261627520371637296)) (.leaf (-54043195528445952))) (.node (.leaf (-513410357520236544)) (.leaf 0))))))
            (.node
              (.node
                (.node (.node (.node (.leaf (-718011140769783058576)) (.leaf (-179737288984939038500))) (.node (.leaf (-142342482561767556074)) (.leaf 81064793292668928))) (.node (.node (.leaf 60345872079432217239) (.leaf 216172782113783808)) (.node (.leaf 212341057181328511468) (.leaf 124235576020785170586))))
                (.node (.node (.node (.leaf (-542372988924200419830)) (.leaf (-54043195528445952))) (.node (.leaf (-652032762169783075576)) (.leaf (-108086391056891904)))) (.node (.node (.leaf (-57317239111307490485)) (.leaf (-54043195528445952))) (.node (.leaf (-54043195528445952)) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf (-649931375036450733716)) (.leaf 197441670722851163786)) (.node (.leaf (-2896246570696028570)) (.leaf 0))) (.node (.node (.leaf (-229999311398695827245)) (.leaf (-216172782113783808))) (.node (.leaf (-486388759756013568)) (.leaf 0))))
                (.node (.node (.node (.leaf 474293223190868094972) (.leaf 216172782113783808)) (.node (.leaf 27021597764222976) (.leaf 0))) (.node (.node (.leaf 307270113226778958439) (.leaf 0)) sdZero1)))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 1466802771229980618832) (.leaf (-1053182603022596768816))) (.node (.leaf (-464544708550880213228)) (.leaf (-378302368699121664)))) (.node (.node (.leaf 17970724928618330500) (.leaf 567453553048682496)) (.node (.leaf 443768606237290394428) (.leaf (-98691303594311183680)))))
                (.node (.node (.node (.leaf (-986263643885792861056)) (.leaf 189151184349560832)) (.node (.leaf 3993457281156763280) (.leaf (-99042584365246082364)))) (.node (.node (.leaf (-411590877054683417344)) (.leaf 595260429289040815036)) (.node (.leaf (-81064793292668928)) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf (-210877576466293790616)) (.leaf 1120196932260399666736)) (.node (.leaf 156563496372484168584) (.leaf (-459367161991790592)))) (.node (.node (.leaf 74478147014205288480) (.leaf (-243194379878006784))) (.node (.leaf (-54043195528445952)) (.leaf 0))))
                (.node (.node (.node (.leaf (-735027799707285006064)) (.leaf 54043195528445952)) (.node (.leaf 3873075013828417072) (.leaf 0))) (.node (.node (.leaf 55803463734696040412) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf 331543379838442345992) (.leaf (-862892998007994481352))) (.node (.leaf 77575751670332242484) (.leaf (-108086391056891904)))) (.node (.node (.leaf 546343541694654220604) (.leaf (-15032932893321877696))) (.node (.leaf (-3359664656308180528)) (.leaf 0))))
                (.node (.node (.node (.leaf 49009536344621887212) (.leaf (-3062427080901727792))) (.node (.leaf (-170691349317278660192)) (.leaf 0))) (.node (.node (.leaf 286205903433704017352) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-89885313681734053696)) (.leaf 27021597764222976)) (.node (.leaf (-146402326081408481564)) (.leaf 0))) (.node (.node (.leaf (-397815624854235358492)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 41240708590910526476) (.leaf 0)) sdZero1) sdZero2)))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 21496451479019118336) (.leaf (-492439918220571380576))) (.node (.leaf 1222749999397744769488) (.leaf (-540431955284459520)))) (.node (.node (.leaf (-81340738031582022736)) (.leaf 627495162084665201248)) (.node (.leaf 161758283714298051568) (.leaf (-216172782113783808)))))
                (.node (.node (.node (.leaf (-270190304875721103232)) (.leaf (-770918316948080622160))) (.node (.leaf 123450303978915412704) (.leaf 810647932926689280))) (.node (.node (.leaf (-152559700329496498464)) (.leaf 39442298213698499600)) (.node (.leaf (-702561541869797376)) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf (-193024002945753388256)) (.leaf (-68676748298387672272))) (.node (.leaf (-120589156963203568704)) (.leaf 0))) (.node (.node (.leaf (-369449599037509899296)) (.leaf (-13627809809582282944))) (.node (.leaf 27021597764222976) (.leaf 0))))
                (.node (.node (.node (.leaf (-404686856590296288)) (.leaf (-4062226198177977904))) (.node (.leaf (-2981362287609058864)) (.leaf 0))) (.node (.node (.leaf 35889686469722338720) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf 1009531806813659807200) (.leaf 866523119269971639872)) (.node (.leaf (-164090711199985311808)) (.leaf (-351280770934898688)))) (.node (.node (.leaf 269645582834231049056) (.leaf (-35758374384219643360))) (.node (.leaf (-135107988821114880)) (.leaf 0))))
                (.node (.node (.node (.leaf 773697267988797204256) (.leaf (-2684124712202606128))) (.node (.leaf 414746570513197921504) (.leaf 0))) (.node (.node (.leaf 901059860755360632800) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 1067443155241064899152) (.leaf (-459367161991790592))) (.node (.leaf (-227106445241520057808)) (.leaf 0))) (.node (.node (.leaf (-85055987374503765888)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-1745647918793333300656)) (.leaf 0)) sdZero1) sdZero2))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 867118897253446864944) (.leaf 121597189939003392)) (.node (.leaf 581927653647274552304) (.leaf 121597189939003392))) (.node (.node (.leaf 425427833967329589776) (.leaf 17365776834589585136)) (.node (.leaf 1630282399397910064) (.leaf 0))))
                (.node (.node (.node (.leaf (-266555731475924211536)) (.leaf 648518346341351424)) (.node (.leaf (-132358434050524678352)) (.leaf 0))) (.node (.node (.leaf (-45914637243118434352)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 230910263557828644384) (.leaf 108086391056891904)) (.node (.leaf 266184703901708339904) (.leaf 0))) (.node (.node (.leaf (-372986217306489091280)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-96650356777340631552)) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf 1078451289871873683856) (.leaf (-189151184349560832))) (.node (.leaf (-102702515126459254960)) (.leaf 0))) (.node (.node (.leaf 275829983214475459296) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 318130576764298906784) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 487301272971235579920) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))))
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-237850150783259461280)) (.leaf 2491517965420357891744)) (.node (.leaf (-859584125026740129376)) (.leaf (-378302368699121664)))) (.node (.node (.leaf 317209293584766880864) (.leaf (-1082437594658887156848))) (.node (.leaf 14357392949216303296) (.leaf 702561541869797376))))
                (.node (.node (.node (.leaf 577759992534901901664) (.leaf (-13227359961184938752))) (.node (.leaf 141736460844195870592) (.leaf 594475150812905472))) (.node (.node (.leaf (-544421407866361762544)) (.leaf 17608971214467591920)) (.node (.leaf (-4062226198177977904)) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf 366776593233335493680) (.leaf (-197842622403547258752))) (.node (.leaf 220107646914072633248) (.leaf 621496748577128448))) (.node (.node (.leaf (-446353355189558134368)) (.leaf (-94926314971539658512))) (.node (.leaf (-108086391056891904)) (.leaf 0))))
                (.node (.node (.node (.leaf 955724098412190868656) (.leaf (-3035405483137504816))) (.node (.leaf (-330337110756576399216)) (.leaf 0))) (.node (.node (.leaf 188480719164932615792) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf (-847326473295293113072)) (.leaf (-375838109437553588064))) (.node (.leaf (-92080060672751714528)) (.leaf 513410357520236544))) (.node (.node (.leaf (-468152059614758477344)) (.leaf (-114426798029502858752))) sdZero1))
                (.node (.node (.node (.leaf 255311262256969107184) (.leaf (-4323455642275676160))) (.node (.leaf (-177548878423943959904)) (.leaf 0))) (.node (.node (.leaf (-269182228775848642432)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 482777162388874440096) (.leaf 24607503038270714240)) (.node (.leaf (-127649283872621797056)) (.leaf 0))) (.node (.node (.leaf (-261660561037426896288)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-439812515398628273472)) (.leaf 0)) sdZero1) sdZero2))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 804598988886931360672) (.leaf (-2818571066154607424096))) (.node (.leaf 216396701486829554032) (.leaf (-81064793292668928)))) (.node (.node (.leaf (-659761512060695452608)) (.leaf (-9151273111396428896))) (.node (.leaf 42531746892364450368) (.leaf 0))))
                (.node (.node (.node (.leaf (-1362817660632164974128)) (.leaf (-972777519512027136))) (.node (.leaf 84685191416029779072) (.leaf 0))) (.node (.node (.leaf (-185012968117567543360)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-207582521265211588080)) (.leaf (-31200772892741120384))) (.node (.leaf 117110922741705464880) (.leaf 0))) (.node (.node (.leaf (-17374692774537875504)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-123910034588193797648)) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf 7804702231458535696) (.leaf 1053842312804696064)) (.node (.leaf 21590132619352900896) (.leaf 0))) (.node (.node (.leaf (-1302434362343585122192)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-607250999133156912192)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 128065845107751013984) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 787151664429287860992) (.leaf (-2280117382795208747744))) (.node (.leaf 3654716141338397820576) (.leaf (-999799117276250112)))) (.node (.node (.leaf (-1831221481671783302064)) (.leaf (-60528007009075695456))) (.node (.leaf (-28282440334205038976)) (.leaf 0))))
                (.node (.node (.node (.leaf 564247189577573419536) (.leaf 3909083145137171552)) (.node (.leaf (-99799189102644325696)) (.leaf 0))) (.node (.node (.leaf 276117730870578787296) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 377989361072762527200) (.leaf (-1621295865853378560))) sdZero1) (.node (.node (.leaf (-290759382337089152800)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 383803250298776333120) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf (-41883540745721365984)) (.leaf (-20266074328905975072))) (.node (.leaf (-63770598740782452576)) (.leaf 0))) (.node (.node (.leaf 514838634865976492688) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 187417760742130530128) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 843166524340392024160) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-1786607901141440446272)) (.leaf 756604737398243328)) (.node (.leaf 717239102181562876384) (.leaf 0))) (.node (.node (.leaf (-1070860043668245099200)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 2184431354002562114368) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 531038651140059124576) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf 211971598811884652512) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-3168980079284049817520)) (.leaf (-397278222969317471488))) (.node (.leaf 322207818732923470768) (.leaf (-108086391056891904)))) (.node (.node (.leaf (-2350987507859703434784)) (.leaf 297237575406452736)) (.node (.leaf (-731416360976922194848)) (.leaf 243194379878006784))))
                (.node (.node (.node (.leaf 8522689485905369732784) (.leaf (-1394927819758370361264))) (.node (.leaf 4363497573058811661568) (.leaf (-297237575406452736)))) (.node (.node (.leaf 1337173988788334472368) (.leaf (-270215977642229760))) (.node (.leaf (-1053842312804696064)) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf (-1674945714654535519744)) (.leaf (-1886943206514877930432))) (.node (.leaf (-2589403349480862664352)) (.leaf 999799117276250112))) (.node (.node (.leaf 1466228395744695864176) (.leaf 1382029593088422098672)) (.node (.leaf 5197133304275342896) (.leaf 0))))
                (.node (.node (.node (.leaf 541561020362365929200) (.leaf 675539944105574400)) (.node (.leaf 6341026943917239392) (.leaf 0))) (.node (.node (.leaf (-675539944105574400)) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf 51314618927571069952) (.leaf 2372689644587216397632)) (.node (.leaf (-1001938155840433732784)) (.leaf 2134706223373615104))) (.node (.node (.leaf (-2011926400739516812832)) (.leaf (-228745509667948825600))) (.node (.leaf (-1945555039024054272)) (.leaf 0))))
                (.node (.node (.node (.leaf (-3135279749667487061680)) (.leaf 542887758827341759152)) (.node (.leaf (-4401164484105404726560)) (.leaf 0))) (.node (.node (.leaf (-486322878158931681200)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-545105934505968604576)) (.leaf 8457698103071163024)) (.node (.leaf 3616826170004365922704) (.leaf 0))) (.node (.node (.leaf 46972275459241549936) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 1806023470772277342128) (.leaf 0)) sdZero1) sdZero2))))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 1861112969910856937296) (.leaf (-123776208858793379984))) (.node (.leaf 2339916930899492262992) (.leaf 459367161991790592))) (.node (.node (.leaf (-2762414147727199498080)) (.leaf 52529676067996323024)) (.node (.leaf 2197735952446592560) (.leaf 0))))
                (.node (.node (.node (.leaf (-1223664229111039989248)) (.leaf 950109867776762657344)) (.node (.leaf (-1705263076311064608832)) (.leaf 0))) (.node (.node (.leaf (-950109867776762657344)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 1505672021968016197568) (.leaf 83226025136761738368)) (.node (.leaf 225369030254395576640) (.leaf 0))) (.node (.node (.leaf (-325572323016528623936)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-1064144332683430997696)) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf 1446652943352633774528) (.leaf 56672967059466969856)) (.node (.leaf 395525331175720357056) (.leaf 0))) (.node (.node (.leaf (-71084403204211719104)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-1006338934213335852608)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 995175011117211405824) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-2781963580563030051136)) (.leaf 1689209318555320664384)) (.node (.leaf (-4672635221819953605440)) (.leaf 81064793292668928))) (.node (.node (.leaf 510665265536184111104) (.leaf 255838999700528053632)) (.node (.leaf (-756604737398243328)) (.leaf 0))))
                (.node (.node (.node (.leaf (-7248661141104089286656)) (.leaf (-28930958680546390400))) (.node (.leaf (-8953105840391484275520)) (.leaf 0))) (.node (.node (.leaf 142493065581594113920) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-2264581133674374185824)) (.leaf (-42153444523665328704))) (.node (.leaf (-4968619916895464759232)) (.leaf 0))) (.node (.node (.leaf 325464236625471732032) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-1194281596351448679040)) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf (-818723991809010044848)) (.leaf 540431955284459520)) (.node (.leaf (-4171054666095225946048)) (.leaf 0))) (.node (.node (.leaf 347892038775515545184) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-1767076004852825522272)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf (-1985496722585552157056)) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 1356193353857944703776) (.leaf (-1972576636788277248))) (.node (.leaf 1053842312804696064) (.leaf 0))) (.node (.node (.leaf (-3029584121427350881696)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-1109479189422903214272)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 140162336952087690624) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf 216092165080063742800) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4))))
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-1252859897598882304016)) (.leaf 3677221729267761400384)) (.node (.leaf (-3336251087048942487360)) (.leaf 810647932926689280))) (.node (.node (.leaf (-3805643831639350089088)) (.leaf (-199409227020939090560))) (.node (.leaf (-1486187877032263680)) (.leaf 0))))
                (.node (.node (.node (.leaf (-12991208392776531810592)) (.leaf (-14843781708972316864))) (.node (.leaf (-16390392092878388492608)) (.leaf 0))) (.node (.node (.leaf (-98285979627847839040)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf (-2604861551241491551328)) (.leaf (-27633921987863687552))) (.node (.leaf (-526046539359634255360)) (.leaf 0))) (.node (.node (.leaf (-129216536542946729664)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 2469292765270984825600) (.leaf 0)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf (-1679626480486490309712)) (.leaf (-56672967059466969856))) (.node (.leaf (-1163131831773273023296)) (.leaf 0))) (.node (.node (.leaf 71084403204211719104) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 610907905462531907648) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 540037990077893926656) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf (-145254862940400528144)) (.leaf 28822872289489498496)) (.node (.leaf 385034827434001305152) (.leaf 0))) (.node (.node (.leaf (-127541197481564905152)) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf 866454694378389522752) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 141075297420465065088) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf 121710349960899090864) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4)))
        (.node
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 390143097311343615072) (.leaf (-675539944105574400))) (.node (.leaf 702561541869797376) (.leaf 0))) (.node (.node (.leaf 5167390467437219252096) (.leaf 0)) sdZero1))
                (.node (.node (.node (.leaf (-3505186721403544624544)) (.leaf 0)) sdZero1) sdZero2))
              (.node
                (.node (.node (.node (.leaf 347601992960827540704) (.leaf 0)) sdZero1) sdZero2)
                sdZero3))
            (.node
              (.node
                (.node (.node (.node (.leaf 355294099792955928896) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4))
          (.node
            (.node
              (.node
                (.node (.node (.node (.leaf 711020545150139425408) (.leaf 0)) sdZero1) sdZero2)
                sdZero3)
              sdZero4)
            sdZero5)))))

/-- Verification check for `specDual_d5_i5`. -/
theorem specDual_d5_i5_ok : checkSmallSpecDual 5 8 5 specDual_d5_i5 = true := by
  decide +kernel

/-- Interior spectral dual witness for order `5`, width `8`, and spin index `6`. -/
def specDual_d5_i6 : Vec 10 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node sdZero2 (.node (.node (.leaf (-1)) (.leaf (-1))) sdZero1))
                (.node (.node (.node (.leaf 1) (.leaf 0)) (.node (.leaf 0) (.leaf 1))) (.node (.node (.leaf (-1)) (.leaf 0)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 0) (.leaf (-1))) sdZero1) (.node (.node (.leaf 1) (.leaf 0)) (.node (.leaf (-1)) (.leaf 0))))
                (.node sdZero2 (.node (.node (.leaf 1) (.leaf 0)) sdZero1))))
            (.node
              (.node
                (.node (.node (.node (.leaf 0) (.leaf (-1))) (.node (.leaf 2) (.leaf (-1)))) (.node sdZero1 (.node (.leaf 1) (.leaf 0))))
                (.node sdZero2 (.node (.node (.leaf 0) (.leaf 1)) sdZero1)))
              (.node
                (.node (.node (.node (.leaf 0) (.leaf (-1))) sdZero1) sdZero2)
                (.node (.node sdZero1 (.node (.leaf 1) (.leaf 0))) sdZero2))))
          (.node
            (.node
              (.node
                (.node (.node sdZero1 (.node (.leaf 0) (.leaf 1))) (.node (.node (.leaf 0) (.leaf (-2))) (.node (.leaf 0) (.leaf (-1)))))
                (.node (.node (.node (.leaf 0) (.leaf (-1))) sdZero1) (.node (.node (.leaf 0) (.leaf (-2))) sdZero1)))
              (.node
                (.node (.node sdZero1 (.node (.leaf 0) (.leaf (-1)))) (.node (.node (.leaf 0) (.leaf 3)) sdZero1))
                (.node (.node (.node (.leaf 0) (.leaf 3)) sdZero1) sdZero2)))
            (.node
              (.node
                (.node (.node (.node (.leaf 0) (.leaf (-1))) sdZero1) (.node (.node (.leaf 0) (.leaf 2)) sdZero1))
                sdZero3)
              (.node
                (.node (.node (.node (.leaf 0) (.leaf 1)) sdZero1) sdZero2)
                sdZero3))))
        sdZero7)
      sdZero8)
    (.node
      sdZero8
      sdZero8))

/-- Verification check for `specDual_d5_i6`. -/
theorem specDual_d5_i6_ok : checkSmallSpecDual 5 8 6 specDual_d5_i6 = true := by
  decide +kernel

/-- Interior spectral dual witness for order `5`, width `8`, and spin index `7`. -/
def specDual_d5_i7 : Vec 10 :=
(.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node sdZero2 (.node (.node (.leaf 1) (.leaf 1)) sdZero1))
                (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 1) (.leaf 0))) (.node sdZero1 (.node (.leaf 1) (.leaf 0)))))
              (.node
                (.node (.node (.node (.leaf 0) (.leaf 2)) (.node (.leaf 0) (.leaf 1))) sdZero2)
                (.node sdZero2 (.node (.node (.leaf 0) (.leaf 1)) sdZero1))))
            sdZero5)
          sdZero6)
        sdZero7)
      sdZero8)
    (.node
      sdZero8
      sdZero8))

/-- Verification check for `specDual_d5_i7`. -/
theorem specDual_d5_i7_ok : checkSmallSpecDual 5 8 7 specDual_d5_i7 = true := by
  decide +kernel

end Ruliology.CellularAutomata.Rule30OrderSevenWalshDual
