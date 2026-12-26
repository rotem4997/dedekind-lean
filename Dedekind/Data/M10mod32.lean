import Dedekind.Sylow
import Dedekind.Data.M10mod32Cert
import Dedekind.Data.M10mod32Big41
import Dedekind.Data.M10mod32Big1
import Dedekind.Data.M10mod32Big34
import Dedekind.Data.M10mod32Big43
import Dedekind.Data.M10mod32Big48
import Dedekind.Data.M10mod32Big31
import Dedekind.Data.M10mod32Big42
import Dedekind.Data.M10mod32Big119
import Dedekind.Data.M10mod32Big105
import Dedekind.Data.M10mod32Big108
import Dedekind.Data.M10mod32Big39
import Dedekind.Data.M10mod32Big38
import Dedekind.Data.M10mod32Big2
import Dedekind.Data.M10mod32Big16
import Dedekind.Data.M10mod32Big55
import Dedekind.Data.M10mod32Big45
import Dedekind.Data.M10mod32Big161
import Dedekind.Data.M10mod32Big165
import Dedekind.Data.M10mod32Big57
import Dedekind.Data.M10mod32Small0
import Dedekind.Data.M10mod32Small1
import Dedekind.Data.M10mod32Small2
import Dedekind.Data.M10mod32Small3
import Dedekind.Data.M10mod32Small4
import Dedekind.Data.M10mod32Small5
import Dedekind.Data.M10mod32Small6
import Dedekind.Data.M10mod32Small7
import Dedekind.Data.M10mod32Small8
import Dedekind.Data.M10mod32Small9
import Dedekind.Data.M10mod32Small10
import Dedekind.Data.M10mod32Small11
import Dedekind.Data.M10mod32Small12
import Dedekind.Data.M10mod32Small13
import Dedekind.Data.M10mod32Small14
import Dedekind.Data.M10mod32Small15

/-! Generated file. -/

namespace Dedekind.M10mod32

set_option maxRecDepth 100000

def Good (r : Gens × ℕ) : Prop := Nat.card {f : D 10 // ∀ g ∈ r.1, gEl 10 g • f = f} = r.2

def l0 : List (Gens × ℕ) := [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35, r36, r37, r38, r39]
theorem l0_ok : ∀ r ∈ l0, Good r :=
  List.forall_mem_cons.2 ⟨r0_ok, List.forall_mem_cons.2 ⟨r1_ok, List.forall_mem_cons.2 ⟨r2_ok, List.forall_mem_cons.2 ⟨r3_ok, List.forall_mem_cons.2 ⟨r4_ok, List.forall_mem_cons.2 ⟨r5_ok, List.forall_mem_cons.2 ⟨r6_ok, List.forall_mem_cons.2 ⟨r7_ok, List.forall_mem_cons.2 ⟨r8_ok, List.forall_mem_cons.2 ⟨r9_ok, List.forall_mem_cons.2 ⟨r10_ok, List.forall_mem_cons.2 ⟨r11_ok, List.forall_mem_cons.2 ⟨r12_ok, List.forall_mem_cons.2 ⟨r13_ok, List.forall_mem_cons.2 ⟨r14_ok, List.forall_mem_cons.2 ⟨r15_ok, List.forall_mem_cons.2 ⟨r16_ok, List.forall_mem_cons.2 ⟨r17_ok, List.forall_mem_cons.2 ⟨r18_ok, List.forall_mem_cons.2 ⟨r19_ok, List.forall_mem_cons.2 ⟨r20_ok, List.forall_mem_cons.2 ⟨r21_ok, List.forall_mem_cons.2 ⟨r22_ok, List.forall_mem_cons.2 ⟨r23_ok, List.forall_mem_cons.2 ⟨r24_ok, List.forall_mem_cons.2 ⟨r25_ok, List.forall_mem_cons.2 ⟨r26_ok, List.forall_mem_cons.2 ⟨r27_ok, List.forall_mem_cons.2 ⟨r28_ok, List.forall_mem_cons.2 ⟨r29_ok, List.forall_mem_cons.2 ⟨r30_ok, List.forall_mem_cons.2 ⟨r31_ok, List.forall_mem_cons.2 ⟨r32_ok, List.forall_mem_cons.2 ⟨r33_ok, List.forall_mem_cons.2 ⟨r34_ok, List.forall_mem_cons.2 ⟨r35_ok, List.forall_mem_cons.2 ⟨r36_ok, List.forall_mem_cons.2 ⟨r37_ok, List.forall_mem_cons.2 ⟨r38_ok, List.forall_mem_cons.2 ⟨r39_ok, (fun _ h => absurd h List.not_mem_nil)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

def l1 : List (Gens × ℕ) := [r40, r41, r42, r43, r44, r45, r46, r47, r48, r49, r50, r51, r52, r53, r54, r55, r56, r57, r58, r59, r60, r61, r62, r63, r64, r65, r66, r67, r68, r69, r70, r71, r72, r73, r74, r75, r76, r77, r78, r79]
theorem l1_ok : ∀ r ∈ l1, Good r :=
  List.forall_mem_cons.2 ⟨r40_ok, List.forall_mem_cons.2 ⟨r41_ok, List.forall_mem_cons.2 ⟨r42_ok, List.forall_mem_cons.2 ⟨r43_ok, List.forall_mem_cons.2 ⟨r44_ok, List.forall_mem_cons.2 ⟨r45_ok, List.forall_mem_cons.2 ⟨r46_ok, List.forall_mem_cons.2 ⟨r47_ok, List.forall_mem_cons.2 ⟨r48_ok, List.forall_mem_cons.2 ⟨r49_ok, List.forall_mem_cons.2 ⟨r50_ok, List.forall_mem_cons.2 ⟨r51_ok, List.forall_mem_cons.2 ⟨r52_ok, List.forall_mem_cons.2 ⟨r53_ok, List.forall_mem_cons.2 ⟨r54_ok, List.forall_mem_cons.2 ⟨r55_ok, List.forall_mem_cons.2 ⟨r56_ok, List.forall_mem_cons.2 ⟨r57_ok, List.forall_mem_cons.2 ⟨r58_ok, List.forall_mem_cons.2 ⟨r59_ok, List.forall_mem_cons.2 ⟨r60_ok, List.forall_mem_cons.2 ⟨r61_ok, List.forall_mem_cons.2 ⟨r62_ok, List.forall_mem_cons.2 ⟨r63_ok, List.forall_mem_cons.2 ⟨r64_ok, List.forall_mem_cons.2 ⟨r65_ok, List.forall_mem_cons.2 ⟨r66_ok, List.forall_mem_cons.2 ⟨r67_ok, List.forall_mem_cons.2 ⟨r68_ok, List.forall_mem_cons.2 ⟨r69_ok, List.forall_mem_cons.2 ⟨r70_ok, List.forall_mem_cons.2 ⟨r71_ok, List.forall_mem_cons.2 ⟨r72_ok, List.forall_mem_cons.2 ⟨r73_ok, List.forall_mem_cons.2 ⟨r74_ok, List.forall_mem_cons.2 ⟨r75_ok, List.forall_mem_cons.2 ⟨r76_ok, List.forall_mem_cons.2 ⟨r77_ok, List.forall_mem_cons.2 ⟨r78_ok, List.forall_mem_cons.2 ⟨r79_ok, (fun _ h => absurd h List.not_mem_nil)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

def l2 : List (Gens × ℕ) := [r80, r81, r82, r83, r84, r85, r86, r87, r88, r89, r90, r91, r92, r93, r94, r95, r96, r97, r98, r99, r100, r101, r102, r103, r104, r105, r106, r107, r108, r109, r110, r111, r112, r113, r114, r115, r116, r117, r118, r119]
theorem l2_ok : ∀ r ∈ l2, Good r :=
  List.forall_mem_cons.2 ⟨r80_ok, List.forall_mem_cons.2 ⟨r81_ok, List.forall_mem_cons.2 ⟨r82_ok, List.forall_mem_cons.2 ⟨r83_ok, List.forall_mem_cons.2 ⟨r84_ok, List.forall_mem_cons.2 ⟨r85_ok, List.forall_mem_cons.2 ⟨r86_ok, List.forall_mem_cons.2 ⟨r87_ok, List.forall_mem_cons.2 ⟨r88_ok, List.forall_mem_cons.2 ⟨r89_ok, List.forall_mem_cons.2 ⟨r90_ok, List.forall_mem_cons.2 ⟨r91_ok, List.forall_mem_cons.2 ⟨r92_ok, List.forall_mem_cons.2 ⟨r93_ok, List.forall_mem_cons.2 ⟨r94_ok, List.forall_mem_cons.2 ⟨r95_ok, List.forall_mem_cons.2 ⟨r96_ok, List.forall_mem_cons.2 ⟨r97_ok, List.forall_mem_cons.2 ⟨r98_ok, List.forall_mem_cons.2 ⟨r99_ok, List.forall_mem_cons.2 ⟨r100_ok, List.forall_mem_cons.2 ⟨r101_ok, List.forall_mem_cons.2 ⟨r102_ok, List.forall_mem_cons.2 ⟨r103_ok, List.forall_mem_cons.2 ⟨r104_ok, List.forall_mem_cons.2 ⟨r105_ok, List.forall_mem_cons.2 ⟨r106_ok, List.forall_mem_cons.2 ⟨r107_ok, List.forall_mem_cons.2 ⟨r108_ok, List.forall_mem_cons.2 ⟨r109_ok, List.forall_mem_cons.2 ⟨r110_ok, List.forall_mem_cons.2 ⟨r111_ok, List.forall_mem_cons.2 ⟨r112_ok, List.forall_mem_cons.2 ⟨r113_ok, List.forall_mem_cons.2 ⟨r114_ok, List.forall_mem_cons.2 ⟨r115_ok, List.forall_mem_cons.2 ⟨r116_ok, List.forall_mem_cons.2 ⟨r117_ok, List.forall_mem_cons.2 ⟨r118_ok, List.forall_mem_cons.2 ⟨r119_ok, (fun _ h => absurd h List.not_mem_nil)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

def l3 : List (Gens × ℕ) := [r120, r121, r122, r123, r124, r125, r126, r127, r128, r129, r130, r131, r132, r133, r134, r135, r136, r137, r138, r139, r140, r141, r142, r143, r144, r145, r146, r147, r148, r149, r150, r151, r152, r153, r154, r155, r156, r157, r158, r159]
theorem l3_ok : ∀ r ∈ l3, Good r :=
  List.forall_mem_cons.2 ⟨r120_ok, List.forall_mem_cons.2 ⟨r121_ok, List.forall_mem_cons.2 ⟨r122_ok, List.forall_mem_cons.2 ⟨r123_ok, List.forall_mem_cons.2 ⟨r124_ok, List.forall_mem_cons.2 ⟨r125_ok, List.forall_mem_cons.2 ⟨r126_ok, List.forall_mem_cons.2 ⟨r127_ok, List.forall_mem_cons.2 ⟨r128_ok, List.forall_mem_cons.2 ⟨r129_ok, List.forall_mem_cons.2 ⟨r130_ok, List.forall_mem_cons.2 ⟨r131_ok, List.forall_mem_cons.2 ⟨r132_ok, List.forall_mem_cons.2 ⟨r133_ok, List.forall_mem_cons.2 ⟨r134_ok, List.forall_mem_cons.2 ⟨r135_ok, List.forall_mem_cons.2 ⟨r136_ok, List.forall_mem_cons.2 ⟨r137_ok, List.forall_mem_cons.2 ⟨r138_ok, List.forall_mem_cons.2 ⟨r139_ok, List.forall_mem_cons.2 ⟨r140_ok, List.forall_mem_cons.2 ⟨r141_ok, List.forall_mem_cons.2 ⟨r142_ok, List.forall_mem_cons.2 ⟨r143_ok, List.forall_mem_cons.2 ⟨r144_ok, List.forall_mem_cons.2 ⟨r145_ok, List.forall_mem_cons.2 ⟨r146_ok, List.forall_mem_cons.2 ⟨r147_ok, List.forall_mem_cons.2 ⟨r148_ok, List.forall_mem_cons.2 ⟨r149_ok, List.forall_mem_cons.2 ⟨r150_ok, List.forall_mem_cons.2 ⟨r151_ok, List.forall_mem_cons.2 ⟨r152_ok, List.forall_mem_cons.2 ⟨r153_ok, List.forall_mem_cons.2 ⟨r154_ok, List.forall_mem_cons.2 ⟨r155_ok, List.forall_mem_cons.2 ⟨r156_ok, List.forall_mem_cons.2 ⟨r157_ok, List.forall_mem_cons.2 ⟨r158_ok, List.forall_mem_cons.2 ⟨r159_ok, (fun _ h => absurd h List.not_mem_nil)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

def l4 : List (Gens × ℕ) := [r160, r161, r162, r163, r164, r165, r166, r167, r168, r169, r170, r171, r172, r173, r174, r175, r176, r177, r178, r179, r180, r181, r182, r183, r184, r185, r186, r187, r188, r189, r190, r191, r192, r193, r194, r195, r196, r197, r198, r199]
theorem l4_ok : ∀ r ∈ l4, Good r :=
  List.forall_mem_cons.2 ⟨r160_ok, List.forall_mem_cons.2 ⟨r161_ok, List.forall_mem_cons.2 ⟨r162_ok, List.forall_mem_cons.2 ⟨r163_ok, List.forall_mem_cons.2 ⟨r164_ok, List.forall_mem_cons.2 ⟨r165_ok, List.forall_mem_cons.2 ⟨r166_ok, List.forall_mem_cons.2 ⟨r167_ok, List.forall_mem_cons.2 ⟨r168_ok, List.forall_mem_cons.2 ⟨r169_ok, List.forall_mem_cons.2 ⟨r170_ok, List.forall_mem_cons.2 ⟨r171_ok, List.forall_mem_cons.2 ⟨r172_ok, List.forall_mem_cons.2 ⟨r173_ok, List.forall_mem_cons.2 ⟨r174_ok, List.forall_mem_cons.2 ⟨r175_ok, List.forall_mem_cons.2 ⟨r176_ok, List.forall_mem_cons.2 ⟨r177_ok, List.forall_mem_cons.2 ⟨r178_ok, List.forall_mem_cons.2 ⟨r179_ok, List.forall_mem_cons.2 ⟨r180_ok, List.forall_mem_cons.2 ⟨r181_ok, List.forall_mem_cons.2 ⟨r182_ok, List.forall_mem_cons.2 ⟨r183_ok, List.forall_mem_cons.2 ⟨r184_ok, List.forall_mem_cons.2 ⟨r185_ok, List.forall_mem_cons.2 ⟨r186_ok, List.forall_mem_cons.2 ⟨r187_ok, List.forall_mem_cons.2 ⟨r188_ok, List.forall_mem_cons.2 ⟨r189_ok, List.forall_mem_cons.2 ⟨r190_ok, List.forall_mem_cons.2 ⟨r191_ok, List.forall_mem_cons.2 ⟨r192_ok, List.forall_mem_cons.2 ⟨r193_ok, List.forall_mem_cons.2 ⟨r194_ok, List.forall_mem_cons.2 ⟨r195_ok, List.forall_mem_cons.2 ⟨r196_ok, List.forall_mem_cons.2 ⟨r197_ok, List.forall_mem_cons.2 ⟨r198_ok, List.forall_mem_cons.2 ⟨r199_ok, (fun _ h => absurd h List.not_mem_nil)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

def l5 : List (Gens × ℕ) := [r200, r201, r202, r203, r204, r205, r206, r207, r208, r209, r210, r211, r212, r213, r214, r215, r216, r217, r218, r219, r220, r221, r222, r223, r224, r225, r226, r227, r228, r229, r230, r231, r232, r233, r234, r235, r236, r237, r238, r239]
theorem l5_ok : ∀ r ∈ l5, Good r :=
  List.forall_mem_cons.2 ⟨r200_ok, List.forall_mem_cons.2 ⟨r201_ok, List.forall_mem_cons.2 ⟨r202_ok, List.forall_mem_cons.2 ⟨r203_ok, List.forall_mem_cons.2 ⟨r204_ok, List.forall_mem_cons.2 ⟨r205_ok, List.forall_mem_cons.2 ⟨r206_ok, List.forall_mem_cons.2 ⟨r207_ok, List.forall_mem_cons.2 ⟨r208_ok, List.forall_mem_cons.2 ⟨r209_ok, List.forall_mem_cons.2 ⟨r210_ok, List.forall_mem_cons.2 ⟨r211_ok, List.forall_mem_cons.2 ⟨r212_ok, List.forall_mem_cons.2 ⟨r213_ok, List.forall_mem_cons.2 ⟨r214_ok, List.forall_mem_cons.2 ⟨r215_ok, List.forall_mem_cons.2 ⟨r216_ok, List.forall_mem_cons.2 ⟨r217_ok, List.forall_mem_cons.2 ⟨r218_ok, List.forall_mem_cons.2 ⟨r219_ok, List.forall_mem_cons.2 ⟨r220_ok, List.forall_mem_cons.2 ⟨r221_ok, List.forall_mem_cons.2 ⟨r222_ok, List.forall_mem_cons.2 ⟨r223_ok, List.forall_mem_cons.2 ⟨r224_ok, List.forall_mem_cons.2 ⟨r225_ok, List.forall_mem_cons.2 ⟨r226_ok, List.forall_mem_cons.2 ⟨r227_ok, List.forall_mem_cons.2 ⟨r228_ok, List.forall_mem_cons.2 ⟨r229_ok, List.forall_mem_cons.2 ⟨r230_ok, List.forall_mem_cons.2 ⟨r231_ok, List.forall_mem_cons.2 ⟨r232_ok, List.forall_mem_cons.2 ⟨r233_ok, List.forall_mem_cons.2 ⟨r234_ok, List.forall_mem_cons.2 ⟨r235_ok, List.forall_mem_cons.2 ⟨r236_ok, List.forall_mem_cons.2 ⟨r237_ok, List.forall_mem_cons.2 ⟨r238_ok, List.forall_mem_cons.2 ⟨r239_ok, (fun _ h => absurd h List.not_mem_nil)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

def l6 : List (Gens × ℕ) := [r240, r241, r242, r243, r244, r245, r246, r247, r248, r249, r250, r251, r252, r253, r254, r255, r256, r257, r258, r259, r260, r261, r262, r263, r264, r265, r266, r267, r268, r269, r270, r271, r272, r273, r274, r275, r276, r277, r278, r279]
theorem l6_ok : ∀ r ∈ l6, Good r :=
  List.forall_mem_cons.2 ⟨r240_ok, List.forall_mem_cons.2 ⟨r241_ok, List.forall_mem_cons.2 ⟨r242_ok, List.forall_mem_cons.2 ⟨r243_ok, List.forall_mem_cons.2 ⟨r244_ok, List.forall_mem_cons.2 ⟨r245_ok, List.forall_mem_cons.2 ⟨r246_ok, List.forall_mem_cons.2 ⟨r247_ok, List.forall_mem_cons.2 ⟨r248_ok, List.forall_mem_cons.2 ⟨r249_ok, List.forall_mem_cons.2 ⟨r250_ok, List.forall_mem_cons.2 ⟨r251_ok, List.forall_mem_cons.2 ⟨r252_ok, List.forall_mem_cons.2 ⟨r253_ok, List.forall_mem_cons.2 ⟨r254_ok, List.forall_mem_cons.2 ⟨r255_ok, List.forall_mem_cons.2 ⟨r256_ok, List.forall_mem_cons.2 ⟨r257_ok, List.forall_mem_cons.2 ⟨r258_ok, List.forall_mem_cons.2 ⟨r259_ok, List.forall_mem_cons.2 ⟨r260_ok, List.forall_mem_cons.2 ⟨r261_ok, List.forall_mem_cons.2 ⟨r262_ok, List.forall_mem_cons.2 ⟨r263_ok, List.forall_mem_cons.2 ⟨r264_ok, List.forall_mem_cons.2 ⟨r265_ok, List.forall_mem_cons.2 ⟨r266_ok, List.forall_mem_cons.2 ⟨r267_ok, List.forall_mem_cons.2 ⟨r268_ok, List.forall_mem_cons.2 ⟨r269_ok, List.forall_mem_cons.2 ⟨r270_ok, List.forall_mem_cons.2 ⟨r271_ok, List.forall_mem_cons.2 ⟨r272_ok, List.forall_mem_cons.2 ⟨r273_ok, List.forall_mem_cons.2 ⟨r274_ok, List.forall_mem_cons.2 ⟨r275_ok, List.forall_mem_cons.2 ⟨r276_ok, List.forall_mem_cons.2 ⟨r277_ok, List.forall_mem_cons.2 ⟨r278_ok, List.forall_mem_cons.2 ⟨r279_ok, (fun _ h => absurd h List.not_mem_nil)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

def l7 : List (Gens × ℕ) := [r280, r281, r282, r283, r284, r285, r286, r287, r288, r289, r290, r291, r292, r293, r294, r295, r296, r297, r298, r299, r300, r301, r302, r303, r304, r305, r306, r307, r308, r309, r310, r311, r312, r313, r314, r315, r316, r317, r318, r319]
theorem l7_ok : ∀ r ∈ l7, Good r :=
  List.forall_mem_cons.2 ⟨r280_ok, List.forall_mem_cons.2 ⟨r281_ok, List.forall_mem_cons.2 ⟨r282_ok, List.forall_mem_cons.2 ⟨r283_ok, List.forall_mem_cons.2 ⟨r284_ok, List.forall_mem_cons.2 ⟨r285_ok, List.forall_mem_cons.2 ⟨r286_ok, List.forall_mem_cons.2 ⟨r287_ok, List.forall_mem_cons.2 ⟨r288_ok, List.forall_mem_cons.2 ⟨r289_ok, List.forall_mem_cons.2 ⟨r290_ok, List.forall_mem_cons.2 ⟨r291_ok, List.forall_mem_cons.2 ⟨r292_ok, List.forall_mem_cons.2 ⟨r293_ok, List.forall_mem_cons.2 ⟨r294_ok, List.forall_mem_cons.2 ⟨r295_ok, List.forall_mem_cons.2 ⟨r296_ok, List.forall_mem_cons.2 ⟨r297_ok, List.forall_mem_cons.2 ⟨r298_ok, List.forall_mem_cons.2 ⟨r299_ok, List.forall_mem_cons.2 ⟨r300_ok, List.forall_mem_cons.2 ⟨r301_ok, List.forall_mem_cons.2 ⟨r302_ok, List.forall_mem_cons.2 ⟨r303_ok, List.forall_mem_cons.2 ⟨r304_ok, List.forall_mem_cons.2 ⟨r305_ok, List.forall_mem_cons.2 ⟨r306_ok, List.forall_mem_cons.2 ⟨r307_ok, List.forall_mem_cons.2 ⟨r308_ok, List.forall_mem_cons.2 ⟨r309_ok, List.forall_mem_cons.2 ⟨r310_ok, List.forall_mem_cons.2 ⟨r311_ok, List.forall_mem_cons.2 ⟨r312_ok, List.forall_mem_cons.2 ⟨r313_ok, List.forall_mem_cons.2 ⟨r314_ok, List.forall_mem_cons.2 ⟨r315_ok, List.forall_mem_cons.2 ⟨r316_ok, List.forall_mem_cons.2 ⟨r317_ok, List.forall_mem_cons.2 ⟨r318_ok, List.forall_mem_cons.2 ⟨r319_ok, (fun _ h => absurd h List.not_mem_nil)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

def l8 : List (Gens × ℕ) := [r320, r321, r322, r323, r324, r325, r326, r327, r328, r329, r330, r331, r332, r333, r334, r335, r336, r337, r338, r339, r340, r341, r342, r343, r344, r345, r346, r347, r348, r349, r350, r351, r352, r353, r354, r355, r356, r357, r358, r359]
theorem l8_ok : ∀ r ∈ l8, Good r :=
  List.forall_mem_cons.2 ⟨r320_ok, List.forall_mem_cons.2 ⟨r321_ok, List.forall_mem_cons.2 ⟨r322_ok, List.forall_mem_cons.2 ⟨r323_ok, List.forall_mem_cons.2 ⟨r324_ok, List.forall_mem_cons.2 ⟨r325_ok, List.forall_mem_cons.2 ⟨r326_ok, List.forall_mem_cons.2 ⟨r327_ok, List.forall_mem_cons.2 ⟨r328_ok, List.forall_mem_cons.2 ⟨r329_ok, List.forall_mem_cons.2 ⟨r330_ok, List.forall_mem_cons.2 ⟨r331_ok, List.forall_mem_cons.2 ⟨r332_ok, List.forall_mem_cons.2 ⟨r333_ok, List.forall_mem_cons.2 ⟨r334_ok, List.forall_mem_cons.2 ⟨r335_ok, List.forall_mem_cons.2 ⟨r336_ok, List.forall_mem_cons.2 ⟨r337_ok, List.forall_mem_cons.2 ⟨r338_ok, List.forall_mem_cons.2 ⟨r339_ok, List.forall_mem_cons.2 ⟨r340_ok, List.forall_mem_cons.2 ⟨r341_ok, List.forall_mem_cons.2 ⟨r342_ok, List.forall_mem_cons.2 ⟨r343_ok, List.forall_mem_cons.2 ⟨r344_ok, List.forall_mem_cons.2 ⟨r345_ok, List.forall_mem_cons.2 ⟨r346_ok, List.forall_mem_cons.2 ⟨r347_ok, List.forall_mem_cons.2 ⟨r348_ok, List.forall_mem_cons.2 ⟨r349_ok, List.forall_mem_cons.2 ⟨r350_ok, List.forall_mem_cons.2 ⟨r351_ok, List.forall_mem_cons.2 ⟨r352_ok, List.forall_mem_cons.2 ⟨r353_ok, List.forall_mem_cons.2 ⟨r354_ok, List.forall_mem_cons.2 ⟨r355_ok, List.forall_mem_cons.2 ⟨r356_ok, List.forall_mem_cons.2 ⟨r357_ok, List.forall_mem_cons.2 ⟨r358_ok, List.forall_mem_cons.2 ⟨r359_ok, (fun _ h => absurd h List.not_mem_nil)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

def l9 : List (Gens × ℕ) := [r360, r361, r362, r363, r364, r365, r366, r367, r368, r369, r370, r371, r372, r373, r374, r375, r376, r377, r378, r379, r380, r381, r382, r383, r384, r385, r386, r387, r388, r389, r390, r391, r392, r393, r394, r395, r396, r397, r398, r399]
theorem l9_ok : ∀ r ∈ l9, Good r :=
  List.forall_mem_cons.2 ⟨r360_ok, List.forall_mem_cons.2 ⟨r361_ok, List.forall_mem_cons.2 ⟨r362_ok, List.forall_mem_cons.2 ⟨r363_ok, List.forall_mem_cons.2 ⟨r364_ok, List.forall_mem_cons.2 ⟨r365_ok, List.forall_mem_cons.2 ⟨r366_ok, List.forall_mem_cons.2 ⟨r367_ok, List.forall_mem_cons.2 ⟨r368_ok, List.forall_mem_cons.2 ⟨r369_ok, List.forall_mem_cons.2 ⟨r370_ok, List.forall_mem_cons.2 ⟨r371_ok, List.forall_mem_cons.2 ⟨r372_ok, List.forall_mem_cons.2 ⟨r373_ok, List.forall_mem_cons.2 ⟨r374_ok, List.forall_mem_cons.2 ⟨r375_ok, List.forall_mem_cons.2 ⟨r376_ok, List.forall_mem_cons.2 ⟨r377_ok, List.forall_mem_cons.2 ⟨r378_ok, List.forall_mem_cons.2 ⟨r379_ok, List.forall_mem_cons.2 ⟨r380_ok, List.forall_mem_cons.2 ⟨r381_ok, List.forall_mem_cons.2 ⟨r382_ok, List.forall_mem_cons.2 ⟨r383_ok, List.forall_mem_cons.2 ⟨r384_ok, List.forall_mem_cons.2 ⟨r385_ok, List.forall_mem_cons.2 ⟨r386_ok, List.forall_mem_cons.2 ⟨r387_ok, List.forall_mem_cons.2 ⟨r388_ok, List.forall_mem_cons.2 ⟨r389_ok, List.forall_mem_cons.2 ⟨r390_ok, List.forall_mem_cons.2 ⟨r391_ok, List.forall_mem_cons.2 ⟨r392_ok, List.forall_mem_cons.2 ⟨r393_ok, List.forall_mem_cons.2 ⟨r394_ok, List.forall_mem_cons.2 ⟨r395_ok, List.forall_mem_cons.2 ⟨r396_ok, List.forall_mem_cons.2 ⟨r397_ok, List.forall_mem_cons.2 ⟨r398_ok, List.forall_mem_cons.2 ⟨r399_ok, (fun _ h => absurd h List.not_mem_nil)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

def l10 : List (Gens × ℕ) := [r400, r401, r402, r403, r404, r405, r406, r407, r408, r409, r410, r411, r412, r413, r414, r415, r416, r417, r418, r419, r420, r421, r422, r423, r424, r425, r426, r427, r428, r429, r430, r431, r432, r433, r434, r435, r436, r437, r438, r439]
theorem l10_ok : ∀ r ∈ l10, Good r :=
  List.forall_mem_cons.2 ⟨r400_ok, List.forall_mem_cons.2 ⟨r401_ok, List.forall_mem_cons.2 ⟨r402_ok, List.forall_mem_cons.2 ⟨r403_ok, List.forall_mem_cons.2 ⟨r404_ok, List.forall_mem_cons.2 ⟨r405_ok, List.forall_mem_cons.2 ⟨r406_ok, List.forall_mem_cons.2 ⟨r407_ok, List.forall_mem_cons.2 ⟨r408_ok, List.forall_mem_cons.2 ⟨r409_ok, List.forall_mem_cons.2 ⟨r410_ok, List.forall_mem_cons.2 ⟨r411_ok, List.forall_mem_cons.2 ⟨r412_ok, List.forall_mem_cons.2 ⟨r413_ok, List.forall_mem_cons.2 ⟨r414_ok, List.forall_mem_cons.2 ⟨r415_ok, List.forall_mem_cons.2 ⟨r416_ok, List.forall_mem_cons.2 ⟨r417_ok, List.forall_mem_cons.2 ⟨r418_ok, List.forall_mem_cons.2 ⟨r419_ok, List.forall_mem_cons.2 ⟨r420_ok, List.forall_mem_cons.2 ⟨r421_ok, List.forall_mem_cons.2 ⟨r422_ok, List.forall_mem_cons.2 ⟨r423_ok, List.forall_mem_cons.2 ⟨r424_ok, List.forall_mem_cons.2 ⟨r425_ok, List.forall_mem_cons.2 ⟨r426_ok, List.forall_mem_cons.2 ⟨r427_ok, List.forall_mem_cons.2 ⟨r428_ok, List.forall_mem_cons.2 ⟨r429_ok, List.forall_mem_cons.2 ⟨r430_ok, List.forall_mem_cons.2 ⟨r431_ok, List.forall_mem_cons.2 ⟨r432_ok, List.forall_mem_cons.2 ⟨r433_ok, List.forall_mem_cons.2 ⟨r434_ok, List.forall_mem_cons.2 ⟨r435_ok, List.forall_mem_cons.2 ⟨r436_ok, List.forall_mem_cons.2 ⟨r437_ok, List.forall_mem_cons.2 ⟨r438_ok, List.forall_mem_cons.2 ⟨r439_ok, (fun _ h => absurd h List.not_mem_nil)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

def l11 : List (Gens × ℕ) := [r440, r441, r442, r443, r444, r445, r446, r447, r448, r449, r450, r451, r452, r453, r454, r455, r456, r457, r458, r459, r460, r461, r462, r463, r464, r465, r466, r467, r468, r469, r470, r471, r472, r473, r474, r475, r476, r477, r478, r479]
theorem l11_ok : ∀ r ∈ l11, Good r :=
  List.forall_mem_cons.2 ⟨r440_ok, List.forall_mem_cons.2 ⟨r441_ok, List.forall_mem_cons.2 ⟨r442_ok, List.forall_mem_cons.2 ⟨r443_ok, List.forall_mem_cons.2 ⟨r444_ok, List.forall_mem_cons.2 ⟨r445_ok, List.forall_mem_cons.2 ⟨r446_ok, List.forall_mem_cons.2 ⟨r447_ok, List.forall_mem_cons.2 ⟨r448_ok, List.forall_mem_cons.2 ⟨r449_ok, List.forall_mem_cons.2 ⟨r450_ok, List.forall_mem_cons.2 ⟨r451_ok, List.forall_mem_cons.2 ⟨r452_ok, List.forall_mem_cons.2 ⟨r453_ok, List.forall_mem_cons.2 ⟨r454_ok, List.forall_mem_cons.2 ⟨r455_ok, List.forall_mem_cons.2 ⟨r456_ok, List.forall_mem_cons.2 ⟨r457_ok, List.forall_mem_cons.2 ⟨r458_ok, List.forall_mem_cons.2 ⟨r459_ok, List.forall_mem_cons.2 ⟨r460_ok, List.forall_mem_cons.2 ⟨r461_ok, List.forall_mem_cons.2 ⟨r462_ok, List.forall_mem_cons.2 ⟨r463_ok, List.forall_mem_cons.2 ⟨r464_ok, List.forall_mem_cons.2 ⟨r465_ok, List.forall_mem_cons.2 ⟨r466_ok, List.forall_mem_cons.2 ⟨r467_ok, List.forall_mem_cons.2 ⟨r468_ok, List.forall_mem_cons.2 ⟨r469_ok, List.forall_mem_cons.2 ⟨r470_ok, List.forall_mem_cons.2 ⟨r471_ok, List.forall_mem_cons.2 ⟨r472_ok, List.forall_mem_cons.2 ⟨r473_ok, List.forall_mem_cons.2 ⟨r474_ok, List.forall_mem_cons.2 ⟨r475_ok, List.forall_mem_cons.2 ⟨r476_ok, List.forall_mem_cons.2 ⟨r477_ok, List.forall_mem_cons.2 ⟨r478_ok, List.forall_mem_cons.2 ⟨r479_ok, (fun _ h => absurd h List.not_mem_nil)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

def l12 : List (Gens × ℕ) := [r480]
theorem l12_ok : ∀ r ∈ l12, Good r :=
  List.forall_mem_cons.2 ⟨r480_ok, (fun _ h => absurd h List.not_mem_nil)⟩

def reps : Reps := (l0 ++ (l1 ++ (l2 ++ (l3 ++ (l4 ++ (l5 ++ (l6 ++ (l7 ++ (l8 ++ (l9 ++ (l10 ++ (l11 ++ (l12))))))))))))).toArray

theorem reps_ok : ∀ r ∈ reps.toList, Good r := by
  show ∀ r ∈ l0 ++ (l1 ++ (l2 ++ (l3 ++ (l4 ++ (l5 ++ (l6 ++ (l7 ++ (l8 ++ (l9 ++ (l10 ++ (l11 ++ (l12)))))))))))), _
  exact List.forall_mem_append.2 ⟨l0_ok, List.forall_mem_append.2 ⟨l1_ok, List.forall_mem_append.2 ⟨l2_ok, List.forall_mem_append.2 ⟨l3_ok, List.forall_mem_append.2 ⟨l4_ok, List.forall_mem_append.2 ⟨l5_ok, List.forall_mem_append.2 ⟨l6_ok, List.forall_mem_append.2 ⟨l7_ok, List.forall_mem_append.2 ⟨l8_ok, List.forall_mem_append.2 ⟨l9_ok, List.forall_mem_append.2 ⟨l10_ok, List.forall_mem_append.2 ⟨l11_ok, l12_ok⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

instance : Fact (Nat.Prime cert.p) := ⟨show Nat.Prime 2 by norm_num⟩

theorem check_ok : cert.check reps 16 = true := by native_decide

theorem main : (M 10 : ℤ) ≡ 16 [ZMOD 32] := by
  have h := Cert.sound cert reps 16 check_ok reps_ok
  have e : ((cert.p : ℤ) ^ cert.k) = 32 := by show (((2 : ℕ) : ℤ) ^ 5) = 32; norm_num
  rw [e] at h
  exact h

end Dedekind.M10mod32
