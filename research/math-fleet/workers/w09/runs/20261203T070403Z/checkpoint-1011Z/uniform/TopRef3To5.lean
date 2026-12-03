import TopBox

namespace MO121687.TopBox

set_option maxHeartbeats 0
set_option maxRecDepth 10000000

def refU3 : Array ℕ := #[13225,39330,38985,12656]
def refV3 : Array ℕ := #[5654666679,3400123350,667166175,42242200]
theorem checkRef_3 : checkRef 3 refU3 refV3 = true := by decide +kernel

def refU4 : Array ℕ := #[1520875,6030600,8967240,5873280,1417248]
def refV4 : Array ℕ := #[18145825372911,14547994440200,4304556161100,547965818400,25303077800]
theorem checkRef_4 : checkRef 4 refU4 refV4 = true := by decide +kernel

def refU5 : Array ℕ := #[34371775,170364450,337766040,334776960,162983520,31179456]
def refV5 : Array ℕ := #[4826789549194326,4837208151366500,1918516766801375,368278693783000,34190783877250,1227199273300]
theorem checkRef_5 : checkRef 5 refU5 refV5 = true := by decide +kernel

end MO121687.TopBox
