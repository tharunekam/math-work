prelude
import Init.Data.Array.Basic
import W138RawPage0
import W138RawPage1
import W138RawPage2
import W138RawPage3
import W138RawPage4
namespace W93Proof
noncomputable def lARead (i : Nat) : Nat := ((if i < 1152 then (if i < 512 then (if i < 256 then (if i < 128 then lA0 else lA1) else (if i < 384 then lA2 else lA3)) else (if i < 768 then (if i < 640 then lA4 else lA5) else (if i < 896 then lA6 else (if i < 1024 then lA7 else lA8)))) else (if i < 1664 then (if i < 1408 then (if i < 1280 then lA9 else lA10) else (if i < 1536 then lA11 else lA12)) else (if i < 1920 then (if i < 1792 then lA13 else lA14) else (if i < 2048 then lA15 else (if i < 2176 then lA16 else lA17)))))).getD (i % 128) 0
end W93Proof
