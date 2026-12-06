import {mkdirSync,readFileSync,writeFileSync} from "node:fs";
import {join} from "node:path";
function alignmentSeven(plan,witness) {
 const {cutoff,width,fixed_primes,representatives,transports}=plan;
 if(cutoff!==witness.cutoff||width!==witness.length+1||fixed_primes.join(",")!=="2,3,5,7"||representatives.length!==18||transports.length!==87)throw Error("incorrect witness or alignment plan");
 const ns="Fleet687.AlignSeven"+cutoff;
 const make=(stem,deps,parts)=>["prelude",...deps.map(x=>"import "+x),"","namespace "+ns,"","open Fleet687.Weighted","","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 0","",...parts,"","end "+ns,""].join("\n");
 const labels=new Set(),files={},audit={},mods=[];
 const add=(stem,deps,rows,names)=>{files[stem+".lean"]=make(stem,deps,rows);mods.push(stem);audit[stem]=names.map(s=>ns+"."+s)};
 const profile=rs=>"["+rs.map((r,i)=>"("+fixed_primes[i]+", "+r+")").reverse().join(", ")+"]";
 const split=k=>[0,...k.split("-").map(Number)],id=k=>k.replaceAll("-","_");
 const ps=witness.primes;
 add("SevenSpec"+cutoff,["WeightedCover"],["def spec : Spec := ⟨"+JSON.stringify(ps)+", "+width+", "+(Math.floor(Math.log2(cutoff))+1)+"⟩"],[]);
 const chunk=9,transportStems=[];
 for(let j=0;j<transports.length;j+=chunk){
   const stem="SevenMove"+cutoff+"_"+String(j/chunk).padStart(2,"0"),rows=[],names=[];
   for(const m of transports.slice(j,j+chunk)){
     const {source,target,sign,shift}=m;
     if(!representatives.includes(source)||representatives.includes(target)||labels.has(target))throw Error("duplicate or ineligible relation");
     labels.add(target);
     const name="transfer_"+id(target);names.push(name);
     const move=sign===1?(shift>=0?"n + "+shift:"n - "+(-shift)):shift+" - n";
     const back=sign===1?(shift>=0?"r + p - "+shift+" % p":"r + "+(-shift)):shift+" + p - r";
     rows.push("theorem "+name+" : TransportOK spec "+profile(split(source))+" "+profile(split(target)),
       "    (fun n => "+move+") (fun "+(sign===1&&shift<0?"_p":"p")+" r => "+back+") = true := by decide +kernel","","#print axioms "+name,"");
   }
   add(stem,["Transport","SevenSpec"+cutoff],rows,names);transportStems.push(stem);
 }
 const n=k=>"blocked_"+id(k);
 const rows=["/-- An obstruction in each of the eighteen source classes rules out every even-normalized residue cover. -/","theorem even_of_sources"];
 for(const s of representatives)rows.push("    ("+n(s)+" : BlockedFromPrimes spec "+profile(split(s))+")");
 rows.push("    : BlockedFromPrimes spec [(2, 0)] := by");
 for(const m of transports)rows.push("  have "+n(m.target)+" : BlockedFromPrimes spec "+profile(split(m.target))+" :=","    blocked_of_transport transfer_"+id(m.target)+" "+n(m.source));
 const branch=(rs,p,children,name)=>{
   let cases="(fun i : Fin 0 => Fin.elim0 i)";
   for(const c of children.slice().reverse())cases="(Fin.cases "+c+" "+cases+")";
   if(children.length!==p)throw Error("incomplete children");
   rows.push("  "+(name?"have "+name+" : BlockedFromPrimes spec "+profile(rs)+" :=":"exact"),
    "    blockedFromPrimes_of_all_residues "+profile(rs)+" "+p+" (by decide)","      "+cases);
 };
 for(let b=0;b<3;b++){
   for(let c=0;c<5;c++)branch([0,b,c],7,Array.from({length:7},(_,r)=>n([b,c,r].join("-"))),"phase_"+b+"_"+c);
   branch([0,b],5,Array.from({length:5},(_,c)=>"phase_"+b+"_"+c),"phase_"+b);
 }
 branch([0],3,["phase_0","phase_1","phase_2"],null);
 rows.push("","#print axioms even_of_sources");
 add("SevenCases"+cutoff,["Init.Data.Fin.Lemmas",...transportStems],rows,["even_of_sources"]);
 if(labels.size+representatives.length!==105)throw Error("incomplete residue partition");
 return {files,modules:mods,contract:audit};
}
const [planFile,witnessFile,target]=process.argv.slice(2);
const x=alignmentSeven(JSON.parse(readFileSync(planFile)),JSON.parse(readFileSync(witnessFile)));
mkdirSync(target,{recursive:true});for(const [name,source] of Object.entries(x.files))writeFileSync(join(target,name),source);
writeFileSync(join(target,"modules.txt"),["WeightedCover","Transport",...x.modules].join("\n")+"\n");
const contract={WeightedCover:["leafOK_of_bucketOK","blockedFromPrimes_of_leaf","blockedFromPrimes_of_all_residues"].map(s=>"Fleet687.Weighted."+s),Transport:["Fleet687.Weighted.blocked_of_transport"],...x.contract};
writeFileSync(join(target,"declarations.json"),JSON.stringify(contract,null,2)+"\n");
