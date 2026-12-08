function missingOrdinary(closures,preassigned,P=5760){
 const fixed=new Map(preassigned),chars=[...new Set(closures.flatMap(o=>o.classes.map(x=>x[0])))],F=new Map,periods=new Map;
 function pow(a,e,n){let x=1n;while(e){if(e&1n)x=x*a%n;a=a*a%n;e>>=1n}return x}
 function hasRoot(v,q){if(!v)return false;return pow(BigInt(v),BigInt(q-1)/2n,BigInt(q))===1n}
 const cache=new Map;
 for(const q of chars){let a=0,b=1,fs=[];do{fs.push(a);[a,b]=[b,(a+b)%q]}while(a||b!==1);if(P%fs.length)throw Error("period");F.set(q,fs);periods.set(q,fs.length)}
 const required=Array.from({length:P},()=>[]),domains=new Map;
 for(let k=0;k<P;k++)for(let row=0;row<closures.length;row++){const needed=[];let good=true;
 for(const [q,b]of closures[row].classes){const f=F.get(q),v=((b-11+f[k%f.length])%q+q)%q;if(fixed.has(q)){if(fixed.get(q)!==v){good=false;break}}else{let tag=q+"/"+v;if(!cache.has(tag))cache.set(tag,hasRoot(v,q));if(!cache.get(tag)){good=false;break}needed.push([q,v])}}
 if(good){required[k].push([row,needed]);for(const [q,v]of needed){if(!domains.has(q))domains.set(q,new Set);domains.get(q).add(v)}}}
 const unknown=[...domains.keys()],pick=new Map;const choices=[...domains].map(([q,d])=>[q,[...d]]);function score(){let c=0;for(const alts of required)if(alts.some(([r,req])=>req.every(([q,v])=>pick.get(q)===v)))c++;return c}
 let max=-1,win=null,assignments=0,maximizers=0;
 function visit(k){if(k===choices.length){assignments++;const v=score();if(v>max){max=v;win=[...pick];maximizers=1}else if(v===max)maximizers++;return}
 const [q,ls]=choices[k];for(const v of ls){pick.set(q,v);visit(k+1)}}visit(0);
 const occ=[],use=new Set;const assign=new Map(win);for(let k=0;k<P;k++){let best=required[k].find(([r,req])=>req.every(([q,v])=>assign.get(q)===v));if(best){occ.push([k,best[0]]);use.add(best[0])}}
 return {period:P,assignments,maximizers,initial_without_new:required.filter(ls=>ls.some(([a,x])=>!x.length)).length,potential:required.filter(x=>x.length).length,blocked:occ.length,extra_square_residues:win,domain_sizes:choices.map(([q,l])=>[q,l.length]),used_rows:[...use],residues:occ,exit:0}
}
module.exports={missingOrdinary};
