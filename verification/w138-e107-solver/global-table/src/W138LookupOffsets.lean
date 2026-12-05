prelude
import Init.Data.Array.Basic
import W138RawPage10
import W138RawPage11
import W138RawPage12
import W138RawPage13
import W138RawPage14
import W138RawPage5
import W138RawPage6
import W138RawPage7
import W138RawPage8
import W138RawPage9
namespace W93Proof
noncomputable def lDRead (i : Nat) : Nat := ((if i < 3328 then (if i < 1664 then (if i < 768 then (if i < 384 then (if i < 128 then lD0 else (if i < 256 then lD1 else lD2)) else (if i < 512 then lD3 else (if i < 640 then lD4 else lD5))) else (if i < 1152 then (if i < 896 then lD6 else (if i < 1024 then lD7 else lD8)) else (if i < 1408 then (if i < 1280 then lD9 else lD10) else (if i < 1536 then lD11 else lD12)))) else (if i < 2432 then (if i < 2048 then (if i < 1792 then lD13 else (if i < 1920 then lD14 else lD15)) else (if i < 2176 then lD16 else (if i < 2304 then lD17 else lD18))) else (if i < 2816 then (if i < 2560 then lD19 else (if i < 2688 then lD20 else lD21)) else (if i < 3072 then (if i < 2944 then lD22 else lD23) else (if i < 3200 then lD24 else lD25))))) else (if i < 4992 then (if i < 4096 then (if i < 3712 then (if i < 3456 then lD26 else (if i < 3584 then lD27 else lD28)) else (if i < 3840 then lD29 else (if i < 3968 then lD30 else lD31))) else (if i < 4480 then (if i < 4224 then lD32 else (if i < 4352 then lD33 else lD34)) else (if i < 4736 then (if i < 4608 then lD35 else lD36) else (if i < 4864 then lD37 else lD38)))) else (if i < 5888 then (if i < 5376 then (if i < 5120 then lD39 else (if i < 5248 then lD40 else lD41)) else (if i < 5632 then (if i < 5504 then lD42 else lD43) else (if i < 5760 then lD44 else lD45))) else (if i < 6272 then (if i < 6016 then lD46 else (if i < 6144 then lD47 else lD48)) else (if i < 6528 then (if i < 6400 then lD49 else lD50) else (if i < 6656 then lD51 else lD52))))))).getD (i % 128) 0
end W93Proof
