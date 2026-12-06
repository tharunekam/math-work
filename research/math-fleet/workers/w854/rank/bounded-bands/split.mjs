/** Split only at complete declarations. Native messages and artifact hashes
 * identify each numerical certificate independently. The stock submission
 * remains a single file with the original local declaration visibility. */
import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const here=path.dirname(fileURLToPath(import.meta.url));

function expose(text) {
  return text.replace(/^private (?=(?:def|theorem|lemma|abbrev) )/gm, "");
}
function locate(text, marker, from=0) {
  const index=text.indexOf(marker,from);
  if(index<0) throw Error("Missing source boundary: "+marker);
  return index;
}
function splitBands(source) {
  const start=locate(source,"def p512 :");
  const endMarker="end ForwardRanks854.Bands";
  const end=locate(source,endMarker,start);
  const body=source.slice(start,end);
  const cuts=[...body.matchAll(/^def p(\d+) :/gm)].map(row=>row.index);
  const output={BoundedBandBase:expose(source.slice(0,start))+"\n"+endMarker+"\n"};
  let previous="BoundedBandBase";
  for(let index=0;index<cuts.length;index+=6) {
    const name="BoundedBand"+String(1+index/6).padStart(2,"0");
    const group=body.slice(cuts[index],cuts[index+6]??body.length);
    output[name]="import "+previous+"\nnamespace ForwardRanks854.Bands\nopen H2Masks H2WheelF H2TargetOrd\n"+
      expose(group)+"\n"+endMarker+"\n";
    previous=name;
  }
  output.CompactBands="import "+previous+"\n"+source.slice(end+endMarker.length);
  return output;
}
function splitWheel(source) {
  const namespace="WheelTableA10425";
  const begin="namespace "+namespace;
  const close="\nend "+namespace+"\n";
  const pop=locate(source,"namespace ColtonPop");
  const table=locate(source,begin);
  const section="set_option maxRecDepth 24000 in\nset_option maxHeartbeats 0 in\nsection";
  const packetStart=locate(source,section,table);
  const packetEnd=locate(source,"\nend\n",packetStart);
  const tinyStart=locate(source,section,packetEnd);
  const tinyEnd=locate(source,"\nend\n",tinyStart);
  const output={
    BoundedWheelMask:source.slice(0,pop)+"\n#print axioms MSLReuse_ColtonSieve.primeMask_bit\n",
    BoundedByteCounts:"import BoundedWheelMask\n"+source.slice(pop,table),
    BoundedWheelData:"import BoundedByteCounts\n"+expose(source.slice(table,packetStart))+close
  };
  let previous="BoundedWheelData";
  function declarations(stem,body) {
    const lines=body.trim().split("\n").filter(line=>line.trim());
    if(!lines.every(line=>/^private (def|theorem) /.test(line))) throw Error("Unexpected certificate syntax");
    for(let index=0;index<lines.length;index+=2) {
      const name="Bounded"+stem+String(1+index/2).padStart(2,"0");
      const checks=lines.slice(index,index+2).map(line=>
        "set_option maxRecDepth 24000 in\nset_option maxHeartbeats 0 in\n"+expose(line));
      output[name]="import "+previous+"\n"+begin+"\n"+checks.join("\n")+close;
      previous=name;
    }
  }
  declarations("Packets",source.slice(packetStart+section.length,packetEnd));
  output.BoundedWheelFlags="import "+previous+"\n"+begin+"\n"+expose(source.slice(packetEnd+5,tinyStart))+close;
  previous="BoundedWheelFlags";
  declarations("Tiny",source.slice(tinyStart+section.length,tinyEnd));
  output.SmallWheel="import "+previous+"\n"+begin+"\n"+expose(source.slice(tinyEnd+5))+
    "\n#print axioms WheelTableA10425.prime_ok\n#print axioms WheelTableA10425.fast_correct\n";
  return output;
}
const destination=process.argv[2];
if(!destination) throw Error("Specify an output directory for the Lean modules");
fs.mkdirSync(destination,{recursive:true});
const bands=fs.readFileSync(path.join(here,"CompactBands.lean"),"utf8");
const wheel=fs.readFileSync(path.join(here,"../meissel/wheel-primes/balanced/SmallWheel.lean"),"utf8");
for(const [name,source] of Object.entries({...splitBands(bands),...splitWheel(wheel)}))
  fs.writeFileSync(path.join(destination,name+".lean"),source);
