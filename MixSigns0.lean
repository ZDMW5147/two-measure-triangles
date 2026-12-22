module

public import MixTables

/-
Sign certificates for orbit representatives.
-/

@[expose] public section
set_option autoImplicit false

namespace Moments.Sharp.Table
open Arc Fifth
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000

theorem tips1 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,minus,minus⟩,minus⟩ = true := by decide +kernel
def tag1 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,minus,minus⟩,minus⟩,tips1⟩
theorem tips13 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,gap,plus⟩,plus⟩ = true := by decide +kernel
def tag13 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,gap,plus⟩,plus⟩,tips13⟩
theorem tips25 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨false,gap,gap⟩,plus⟩ = true := by decide +kernel
def tag25 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨false,gap,gap⟩,plus⟩,tips25⟩
theorem tips37 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,minus,gap⟩,gap⟩ = true := by decide +kernel
def tag37 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,minus,gap⟩,gap⟩,tips37⟩
theorem tips49 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def tag49 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,plus,gap⟩,gap⟩,tips49⟩
theorem tips61 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,gap,minus⟩,plus⟩ = true := by decide +kernel
def tag61 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,gap,minus⟩,plus⟩,tips61⟩
theorem tips73 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,minus,gap⟩,plus⟩ = true := by decide +kernel
def tag73 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,minus,gap⟩,plus⟩,tips73⟩
theorem tips85 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def tag85 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,plus,gap⟩,gap⟩,tips85⟩
theorem tips97 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,minus,plus⟩,plus⟩ = true := by decide +kernel
def tag97 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,minus,plus⟩,plus⟩,tips97⟩
theorem tips109 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def tag109 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,plus,gap⟩,plus⟩,tips109⟩
theorem tips121 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,gap,minus⟩,gap⟩ = true := by decide +kernel
def tag121 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,gap,minus⟩,gap⟩,tips121⟩
theorem tips133 : inspect plan guide ⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,minus,plus⟩,plus⟩ = true := by decide +kernel
def tag133 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,minus,plus⟩,plus⟩,tips133⟩
theorem tips145 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,gap,minus⟩,minus⟩ = true := by decide +kernel
def tag145 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,gap,minus⟩,minus⟩,tips145⟩
theorem tips157 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,minus,gap⟩,minus⟩ = true := by decide +kernel
def tag157 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,minus,gap⟩,minus⟩,tips157⟩
theorem tips169 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def tag169 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,gap,plus⟩,gap⟩,tips169⟩
theorem tips181 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def tag181 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,gap,gap⟩,plus⟩,tips181⟩
theorem tips193 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def tag193 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,plus⟩,tips193⟩
theorem tips205 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def tag205 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,plus⟩,tips205⟩
theorem tips217 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,gap,plus⟩,⟨true,plus,plus⟩,minus⟩ = true := by decide +kernel
def tag217 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,plus⟩,⟨true,plus,plus⟩,minus⟩,tips217⟩
theorem tips229 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,minus⟩ = true := by decide +kernel
def tag229 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,minus⟩,tips229⟩
theorem tips241 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,minus,gap⟩,minus⟩ = true := by decide +kernel
def tag241 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,minus,gap⟩,minus⟩,tips241⟩
theorem tips253 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def tag253 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,gap,plus⟩,plus⟩,tips253⟩
theorem tips265 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,gap,plus⟩,minus⟩ = true := by decide +kernel
def tag265 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,gap,plus⟩,minus⟩,tips265⟩
theorem tips277 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def tag277 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,plus⟩,tips277⟩
theorem tips289 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,plus,plus⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def tag289 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,plus,plus⟩,⟨true,plus,plus⟩,gap⟩,tips289⟩
theorem tips301 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def tag301 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,plus⟩,gap⟩,tips301⟩
theorem tips313 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def tag313 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,plus⟩,plus⟩,tips313⟩
theorem tips325 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def tag325 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,gap⟩,tips325⟩
theorem tips337 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,minus⟩ = true := by decide +kernel
def tag337 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,minus⟩,tips337⟩
theorem tips349 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,plus,gap⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def tag349 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,plus,gap⟩,⟨true,plus,gap⟩,gap⟩,tips349⟩
theorem tips361 : inspect plan guide ⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,plus,minus⟩,gap⟩ = true := by decide +kernel
def tag361 : Option (Slip plan guide) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,plus,minus⟩,gap⟩,tips361⟩
theorem tips373 : inspect plan guide ⟨⟨false,true,gap⟩,⟨true,gap,gap⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def tag373 : Option (Slip plan guide) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,gap⟩,⟨true,plus,gap⟩,plus⟩,tips373⟩
theorem tips385 : inspect plan guide ⟨⟨false,true,gap⟩,⟨true,plus,gap⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def tag385 : Option (Slip plan guide) := some ⟨⟨⟨false,true,gap⟩,⟨true,plus,gap⟩,⟨true,plus,plus⟩,gap⟩,tips385⟩
theorem tips397 : inspect plan guide ⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,minus⟩ = true := by decide +kernel
def tag397 : Option (Slip plan guide) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,minus⟩,tips397⟩
theorem tips409 : inspect plan guide ⟨⟨true,true,minus⟩,⟨true,minus,gap⟩,⟨true,minus,gap⟩,gap⟩ = true := by decide +kernel
def tag409 : Option (Slip plan guide) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,gap⟩,⟨true,minus,gap⟩,gap⟩,tips409⟩
theorem tips421 : inspect plan guide ⟨⟨true,true,minus⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,minus⟩ = true := by decide +kernel
def tag421 : Option (Slip plan guide) := some ⟨⟨⟨true,true,minus⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,minus⟩,tips421⟩
end Moments.Sharp.Table

namespace Moments.Sharp.Table
open Arc Fifth
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000

theorem tips4 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,minus,gap⟩,gap⟩ = true := by decide +kernel
def tag4 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,minus,gap⟩,gap⟩,tips4⟩
theorem tips16 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨false,gap,minus⟩,minus⟩ = true := by decide +kernel
def tag16 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨false,gap,minus⟩,minus⟩,tips16⟩
theorem tips28 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨false,gap,gap⟩,minus⟩ = true := by decide +kernel
def tag28 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨false,gap,gap⟩,minus⟩,tips28⟩
theorem tips40 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,minus,plus⟩,plus⟩ = true := by decide +kernel
def tag40 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,minus,plus⟩,plus⟩,tips40⟩
theorem tips52 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def tag52 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,plus,plus⟩,plus⟩,tips52⟩
theorem tips64 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def tag64 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,gap,plus⟩,plus⟩,tips64⟩
theorem tips76 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,gap,minus⟩,minus⟩ = true := by decide +kernel
def tag76 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,gap,minus⟩,minus⟩,tips76⟩
theorem tips88 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def tag88 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,plus,plus⟩,plus⟩,tips88⟩
theorem tips100 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,gap,minus⟩,plus⟩ = true := by decide +kernel
def tag100 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,gap,minus⟩,plus⟩,tips100⟩
theorem tips112 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def tag112 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,plus,plus⟩,plus⟩,tips112⟩
theorem tips124 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def tag124 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,gap,plus⟩,gap⟩,tips124⟩
theorem tips136 : inspect plan guide ⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def tag136 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,gap,plus⟩,plus⟩,tips136⟩
theorem tips148 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def tag148 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,minus⟩,tips148⟩
theorem tips160 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,minus,plus⟩,gap⟩ = true := by decide +kernel
def tag160 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,minus,plus⟩,gap⟩,tips160⟩
theorem tips172 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def tag172 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,plus,gap⟩,plus⟩,tips172⟩
theorem tips184 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def tag184 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,gap,plus⟩,plus⟩,tips184⟩
theorem tips196 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,minus⟩ = true := by decide +kernel
def tag196 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,minus⟩,tips196⟩
theorem tips208 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def tag208 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,plus,gap⟩,plus⟩,tips208⟩
theorem tips220 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,plus,gap⟩,⟨true,plus,gap⟩,minus⟩ = true := by decide +kernel
def tag220 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,plus,gap⟩,⟨true,plus,gap⟩,minus⟩,tips220⟩
theorem tips232 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,minus,plus⟩,gap⟩ = true := by decide +kernel
def tag232 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,minus,plus⟩,gap⟩,tips232⟩
theorem tips244 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,minus,plus⟩,gap⟩ = true := by decide +kernel
def tag244 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,minus,plus⟩,gap⟩,tips244⟩
theorem tips256 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def tag256 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,plus,gap⟩,gap⟩,tips256⟩
theorem tips268 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,plus,minus⟩,gap⟩ = true := by decide +kernel
def tag268 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,plus,minus⟩,gap⟩,tips268⟩
theorem tips280 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def tag280 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,plus⟩,tips280⟩
theorem tips292 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,minus⟩ = true := by decide +kernel
def tag292 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,minus⟩,tips292⟩
theorem tips304 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def tag304 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,plus,gap⟩,plus⟩,tips304⟩
theorem tips316 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def tag316 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,plus,plus⟩,plus⟩,tips316⟩
theorem tips328 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def tag328 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,plus,plus⟩,plus⟩,tips328⟩
theorem tips340 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,gap,plus⟩,⟨true,gap,plus⟩,minus⟩ = true := by decide +kernel
def tag340 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,plus⟩,⟨true,gap,plus⟩,minus⟩,tips340⟩
theorem tips352 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,plus,gap⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def tag352 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,plus,gap⟩,⟨true,plus,plus⟩,plus⟩,tips352⟩
theorem tips364 : inspect plan guide ⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def tag364 : Option (Slip plan guide) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,gap⟩,tips364⟩
theorem tips376 : inspect plan guide ⟨⟨false,true,gap⟩,⟨true,plus,minus⟩,⟨true,plus,minus⟩,gap⟩ = true := by decide +kernel
def tag376 : Option (Slip plan guide) := some ⟨⟨⟨false,true,gap⟩,⟨true,plus,minus⟩,⟨true,plus,minus⟩,gap⟩,tips376⟩
theorem tips388 : inspect plan guide ⟨⟨false,true,gap⟩,⟨true,plus,plus⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def tag388 : Option (Slip plan guide) := some ⟨⟨⟨false,true,gap⟩,⟨true,plus,plus⟩,⟨true,plus,plus⟩,gap⟩,tips388⟩
theorem tips400 : inspect plan guide ⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,minus⟩,minus⟩ = true := by decide +kernel
def tag400 : Option (Slip plan guide) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,minus⟩,minus⟩,tips400⟩
theorem tips412 : inspect plan guide ⟨⟨true,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,plus⟩ = true := by decide +kernel
def tag412 : Option (Slip plan guide) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,plus⟩,tips412⟩
theorem tips424 : inspect plan guide ⟨⟨true,true,minus⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def tag424 : Option (Slip plan guide) := some ⟨⟨⟨true,true,minus⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,gap⟩,tips424⟩
end Moments.Sharp.Table

namespace Moments.Sharp.Table
open Arc Fifth
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000

theorem tips7 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,gap,minus⟩,gap⟩ = true := by decide +kernel
def tag7 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,gap,minus⟩,gap⟩,tips7⟩
theorem tips19 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨false,gap,gap⟩,gap⟩ = true := by decide +kernel
def tag19 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨false,gap,gap⟩,gap⟩,tips19⟩
theorem tips31 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨false,gap,plus⟩,gap⟩ = true := by decide +kernel
def tag31 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨false,gap,plus⟩,gap⟩,tips31⟩
theorem tips43 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,gap,minus⟩,plus⟩ = true := by decide +kernel
def tag43 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,gap,minus⟩,plus⟩,tips43⟩
theorem tips55 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,minus,minus⟩,plus⟩ = true := by decide +kernel
def tag55 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,minus,minus⟩,plus⟩,tips55⟩
theorem tips67 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def tag67 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,plus,plus⟩,plus⟩,tips67⟩
theorem tips79 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def tag79 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,gap,gap⟩,minus⟩,tips79⟩
theorem tips91 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,minus,minus⟩,plus⟩ = true := by decide +kernel
def tag91 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,minus,minus⟩,plus⟩,tips91⟩
theorem tips103 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def tag103 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,gap,gap⟩,plus⟩,tips103⟩
theorem tips115 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,minus,gap⟩,minus⟩ = true := by decide +kernel
def tag115 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,minus,gap⟩,minus⟩,tips115⟩
theorem tips127 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def tag127 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,plus,plus⟩,plus⟩,tips127⟩
theorem tips139 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,minus,minus⟩,gap⟩ = true := by decide +kernel
def tag139 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,minus,minus⟩,gap⟩,tips139⟩
theorem tips151 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def tag151 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,gap,plus⟩,gap⟩,tips151⟩
theorem tips163 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,gap⟩ = true := by decide +kernel
def tag163 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,gap⟩,tips163⟩
theorem tips175 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,minus,plus⟩,minus⟩ = true := by decide +kernel
def tag175 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,minus,plus⟩,minus⟩,tips175⟩
theorem tips187 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def tag187 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,plus,plus⟩,gap⟩,tips187⟩
theorem tips199 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def tag199 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,plus,plus⟩,gap⟩,tips199⟩
theorem tips211 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def tag211 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,plus⟩,tips211⟩
theorem tips223 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,plus,gap⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def tag223 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,plus,gap⟩,⟨true,plus,plus⟩,gap⟩,tips223⟩
theorem tips235 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def tag235 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,gap⟩,tips235⟩
theorem tips247 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,gap⟩ = true := by decide +kernel
def tag247 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,gap⟩,tips247⟩
theorem tips259 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def tag259 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,plus,plus⟩,plus⟩,tips259⟩
theorem tips271 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def tag271 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,plus,plus⟩,gap⟩,tips271⟩
theorem tips283 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,gap,plus⟩,⟨true,plus,gap⟩,minus⟩ = true := by decide +kernel
def tag283 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,gap,plus⟩,⟨true,plus,gap⟩,minus⟩,tips283⟩
theorem tips295 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,minus⟩,minus⟩ = true := by decide +kernel
def tag295 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,minus⟩,minus⟩,tips295⟩
theorem tips307 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,minus,gap⟩,gap⟩ = true := by decide +kernel
def tag307 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,minus,gap⟩,gap⟩,tips307⟩
theorem tips319 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def tag319 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,minus⟩,tips319⟩
theorem tips331 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,minus⟩ = true := by decide +kernel
def tag331 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,minus⟩,tips331⟩
theorem tips343 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,gap,plus⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def tag343 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,plus⟩,⟨true,plus,gap⟩,gap⟩,tips343⟩
theorem tips355 : inspect plan guide ⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,gap,minus⟩,minus⟩ = true := by decide +kernel
def tag355 : Option (Slip plan guide) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,gap,minus⟩,minus⟩,tips355⟩
theorem tips367 : inspect plan guide ⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def tag367 : Option (Slip plan guide) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,plus,plus⟩,plus⟩,tips367⟩
theorem tips379 : inspect plan guide ⟨⟨false,true,gap⟩,⟨true,plus,minus⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def tag379 : Option (Slip plan guide) := some ⟨⟨⟨false,true,gap⟩,⟨true,plus,minus⟩,⟨true,plus,gap⟩,plus⟩,tips379⟩
theorem tips391 : inspect plan guide ⟨⟨false,true,plus⟩,⟨true,plus,minus⟩,⟨true,plus,gap⟩,minus⟩ = true := by decide +kernel
def tag391 : Option (Slip plan guide) := some ⟨⟨⟨false,true,plus⟩,⟨true,plus,minus⟩,⟨true,plus,gap⟩,minus⟩,tips391⟩
theorem tips403 : inspect plan guide ⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def tag403 : Option (Slip plan guide) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,minus⟩,tips403⟩
theorem tips415 : inspect plan guide ⟨⟨true,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def tag415 : Option (Slip plan guide) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,plus⟩,plus⟩,tips415⟩
end Moments.Sharp.Table

namespace Moments.Sharp.Table
open Arc Fifth
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000

theorem tips10 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,gap,gap⟩,gap⟩ = true := by decide +kernel
def tag10 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,gap,gap⟩,gap⟩,tips10⟩
theorem tips22 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨false,plus,gap⟩,gap⟩ = true := by decide +kernel
def tag22 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨false,plus,gap⟩,gap⟩,tips22⟩
theorem tips34 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,minus,minus⟩,gap⟩ = true := by decide +kernel
def tag34 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,minus,minus⟩,gap⟩,tips34⟩
theorem tips46 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def tag46 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,gap,gap⟩,plus⟩,tips46⟩
theorem tips58 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,minus,plus⟩,plus⟩ = true := by decide +kernel
def tag58 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,minus,plus⟩,plus⟩,tips58⟩
theorem tips70 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,minus,minus⟩,plus⟩ = true := by decide +kernel
def tag70 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,minus,minus⟩,plus⟩,tips70⟩
theorem tips82 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def tag82 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,gap,plus⟩,gap⟩,tips82⟩
theorem tips94 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,minus,gap⟩,plus⟩ = true := by decide +kernel
def tag94 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,minus,gap⟩,plus⟩,tips94⟩
theorem tips106 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def tag106 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,gap,plus⟩,plus⟩,tips106⟩
theorem tips118 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,minus,plus⟩,minus⟩ = true := by decide +kernel
def tag118 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,minus,plus⟩,minus⟩,tips118⟩
theorem tips130 : inspect plan guide ⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,minus,minus⟩,plus⟩ = true := by decide +kernel
def tag130 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,minus,minus⟩,plus⟩,tips130⟩
theorem tips142 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,plus⟩ = true := by decide +kernel
def tag142 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,plus⟩,tips142⟩
theorem tips154 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def tag154 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,plus,gap⟩,plus⟩,tips154⟩
theorem tips166 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def tag166 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,gap⟩,tips166⟩
theorem tips178 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,gap,minus⟩,gap⟩ = true := by decide +kernel
def tag178 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,gap,minus⟩,gap⟩,tips178⟩
theorem tips190 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,gap,minus⟩,gap⟩ = true := by decide +kernel
def tag190 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,gap,minus⟩,gap⟩,tips190⟩
theorem tips202 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def tag202 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,gap⟩,tips202⟩
theorem tips214 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,gap,plus⟩,⟨true,plus,gap⟩,minus⟩ = true := by decide +kernel
def tag214 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,plus⟩,⟨true,plus,gap⟩,minus⟩,tips214⟩
theorem tips226 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,plus,plus⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def tag226 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,plus,plus⟩,⟨true,plus,plus⟩,gap⟩,tips226⟩
theorem tips238 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def tag238 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,gap,plus⟩,plus⟩,tips238⟩
theorem tips250 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def tag250 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,plus⟩,tips250⟩
theorem tips262 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def tag262 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,gap,gap⟩,minus⟩,tips262⟩
theorem tips274 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def tag274 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,gap⟩,tips274⟩
theorem tips286 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,gap,plus⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def tag286 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,gap,plus⟩,⟨true,plus,plus⟩,gap⟩,tips286⟩
theorem tips298 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def tag298 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,minus⟩,tips298⟩
theorem tips310 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,plus⟩ = true := by decide +kernel
def tag310 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,plus⟩,tips310⟩
theorem tips322 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def tag322 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,plus⟩,gap⟩,tips322⟩
theorem tips334 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,plus,gap⟩,minus⟩ = true := by decide +kernel
def tag334 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,plus,gap⟩,minus⟩,tips334⟩
theorem tips346 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,gap,plus⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def tag346 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,plus⟩,⟨true,plus,plus⟩,gap⟩,tips346⟩
theorem tips358 : inspect plan guide ⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def tag358 : Option (Slip plan guide) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,gap⟩,tips358⟩
theorem tips370 : inspect plan guide ⟨⟨false,true,gap⟩,⟨true,gap,gap⟩,⟨true,plus,minus⟩,gap⟩ = true := by decide +kernel
def tag370 : Option (Slip plan guide) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,gap⟩,⟨true,plus,minus⟩,gap⟩,tips370⟩
theorem tips382 : inspect plan guide ⟨⟨false,true,gap⟩,⟨true,plus,gap⟩,⟨true,plus,gap⟩,minus⟩ = true := by decide +kernel
def tag382 : Option (Slip plan guide) := some ⟨⟨⟨false,true,gap⟩,⟨true,plus,gap⟩,⟨true,plus,gap⟩,minus⟩,tips382⟩
theorem tips394 : inspect plan guide ⟨⟨false,true,plus⟩,⟨true,plus,gap⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def tag394 : Option (Slip plan guide) := some ⟨⟨⟨false,true,plus⟩,⟨true,plus,gap⟩,⟨true,plus,gap⟩,gap⟩,tips394⟩
theorem tips406 : inspect plan guide ⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def tag406 : Option (Slip plan guide) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,plus⟩,gap⟩,tips406⟩
theorem tips418 : inspect plan guide ⟨⟨true,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def tag418 : Option (Slip plan guide) := some ⟨⟨⟨true,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,gap⟩,tips418⟩
end Moments.Sharp.Table

end
