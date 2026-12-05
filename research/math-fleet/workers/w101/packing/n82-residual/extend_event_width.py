"""Adapt the exact event solver to 362-wide strip releases without changing its search rules."""
from pathlib import Path
import sys

def applied(text, old, new):
    if text.count(old) != 1:
        raise ValueError("original event solver differs at " + old)
    return text.replace(old, new)

def prepare(text):
    for old,new in (
            ("max_cut_width = 256", "max_cut_width = 512"),
            ("std::array<std::uint16_t,64>", "std::array<std::uint32_t,64>"),
            ("static_cast<std::uint16_t>(((t-row)<<8)|freed[t])",
             "((static_cast<std::uint32_t>(t-row)<<16)|static_cast<std::uint32_t>(freed[t]))"),
            ("memo && row>0 && side<256", "memo && row>0 && side<=max_cut_width")):
        text = applied(text,old,new)
    text = applied(text, 'if(compact || side>96) for', 'if(!legacy_stream && (compact || side>96)) for')
    text = applied(text, "        } else if ((legacy_stream && need<=48) || (!compact && (need<=96 || need==side))) {", "        } else if (legacy_stream && row>0 && need>48) {\n            // Generate only the still-unused tiles for this release. A suffix\n            // counting zero completions also rules out any of its subsets.\n            auto fill = [&](auto&& self, Mask candidates, int remainder,\n                            Mask chosen, Mask flipped)->bool {\n                if (remainder==0) return attempt({chosen,flipped});\n                for (Mask left=candidates; left; left&=left-1) {\n                    int i=std::countr_zero(left);\n                    Mask bit=Mask(1)<<i;\n                    Mask later=left^bit;\n                    int choices=(rotate && i!=anchor && base_width[i]!=base_height[i])?2:1;\n                    for (int turn=0;turn<choices;++turn) {\n                        int width=turn?base_height[i]:base_width[i];\n                        if (width>remainder || !suffix_count[i+1][remainder-width]) continue;\n                        if (self(self,later,remainder-width,chosen|bit,\n                                 turn?flipped|bit:flipped)) return true;\n                        if (reached_limit) return false;\n                    }\n                }\n                return false;\n            };\n            if (fill(fill,unused,need,0,0)) return true;\n            if (reached_limit) return false;\n        } else if ((legacy_stream && need<=48) || (!compact && (need<=96 || need==side))) {")
    return text

if __name__ == "__main__":
    Path(sys.argv[2]).write_text(prepare(Path(sys.argv[1]).read_text()))
