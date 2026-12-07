// Rebuild and compare the checked table and its ordinary-kernel proof pages.
import { build } from "./classification.mjs";
import { readFileSync } from "node:fs";

function leanShield(entries) {
  const files = {};
  const header = "namespace W51.RightCollar\n\n";
  const end = "\nend W51.RightCollar\n";
  const packSize = 8, slotBits = 54n;
  const packs = [];
  for (let start=0; start<entries.length; start+=packSize) {
    let value = 0n;
    for (let i=0; i<packSize && start+i<entries.length; i++) {
      value |= BigInt(entries[start+i]) << (slotBits * BigInt(i));
    }
    packs.push("0x"+value.toString(16));
  }
  function branch(lo,hi,indent) {
    if (lo+1===hi) return indent+packs[lo];
    const mid = Math.floor((lo+hi)/2);
    return indent+"if i < "+mid+" then\n"+branch(lo,mid,indent+"  ")+
      "\n"+indent+"else\n"+branch(mid,hi,indent+"  ");
  }
  files.W51RightCollarTable = "import W51RightCollar\n\n"+header+
    "/-- Eight 54-bit entries per numeral. The final partial chunk is zero-padded. -/\n"+
    "private def chunk (i : Nat) : Nat :=\n"+branch(0,packs.length,"  ")+"\n\n"+
    "def collarTable : Table := ⟨"+entries.length+
    ", fun i => ((chunk (i/8)) >>> (54*(i%8))) % 18014398509481984⟩\n\n"+
    "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"+
    "theorem starts : InitialChecked collarTable := by decide +kernel\n\n#print axioms starts\n"+end;
  const groups = [];
  for (let origin=0; origin<entries.length; origin+=512) {
    const finish = Math.min(origin+512, entries.length);
    const serial = String(groups.length).padStart(2,"0");
    const module = "W51RightCollarBlock"+serial, name = "block"+serial;
    const lines = ["import W51RightCollarTable","",header.trim(),""];
    const pages = [];
    for (let a=origin; a<finish; a+=32) {
      const b=Math.min(a+32,finish), proof="page_"+a;
      lines.push("set_option maxRecDepth 100000 in","set_option maxHeartbeats 0 in",
        "private theorem "+proof+" : ∀ k : Fin "+(b-a)+", Checked collarTable ("+a+"+k.val) := by",
        "  decide +kernel","");
      pages.push({a,b,proof});
    }
    lines.push("theorem "+name+" (i : Nat) (lo : "+origin+" ≤ i) (hi : i < "+finish+") :",
      "    Checked collarTable i := by");
    for (const {a,b,proof} of pages) {
      lines.push("  by_cases h"+a+" : i < "+b,
        "  · have p := "+proof+" ⟨i-"+a+", by omega⟩",
        "    simpa only [show "+a+"+(i-"+a+")=i by omega] using p");
    }
    lines.push("  omega","","#print axioms "+name,"",end.trim(),"");
    files[module]=lines.join("\n");
    groups.push({module,name,origin,finish});
  }
  const lines = [...groups.map(g=>"import "+g.module),"",header.trim(),"",
    "theorem all_states (i : Nat) (hi : i < collarTable.size) : Checked collarTable i := by",
    "  change i < "+entries.length+" at hi"];
  for (const {name,origin,finish} of groups) {
    lines.push("  by_cases h"+origin+" : i < "+finish,
      "  · exact "+name+" i (by omega) h"+origin);
  }
  lines.push("  omega","","/-- All ten admissible patterns produce the same white-phase trace. -/",
    "theorem white_right_mode (u : Half) (run : Driven u) (clock : Wall u) (m : Fin 10) (collar : CollarMode u m)",
    "    (t : Nat) (white : t%2=0) : u t 1 = decide (t%4=2) :=",
    `  white_right_of_table collarTable starts all_states u run clock m collar t white`,"",
    "private theorem zero_mode : ∀ j : Fin 22, lowBit 0 j.val = decide (j.val=5) := by decide +kernel","",
    "theorem white_right (u : Half) (run : Driven u) (clock : Wall u) (collar : Collar22 u)",
    "    (t : Nat) (white : t%2=0) : u t 1 = decide (t%4=2) :=",
    "  white_right_mode u run clock 0 (fun j => (collar j).trans (zero_mode j).symm) t white","",
    "#print axioms all_states","#print axioms white_right_mode","#print axioms white_right","",end.trim(),"");
  files.W51RightCollar22=lines.join("\n");
  return files;
}

for (const [name, text] of Object.entries(leanShield(build('union').records))) {
  const file = new URL("./"+name+".lean", import.meta.url);
  if (readFileSync(file, "utf8").replaceAll("\r\n", "\n") !== text)
    throw Error("Compiled source diverges from generated certificate: "+name);
}
