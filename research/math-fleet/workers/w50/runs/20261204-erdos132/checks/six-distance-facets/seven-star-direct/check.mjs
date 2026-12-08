// Rebuild and independently check every signed partial-spoke assignment at seven pins.
// node seven-star-direct/check.mjs <six-distance-facets-directory> [output-directory]
import {readFileSync,readdirSync,writeFileSync,mkdirSync} from "node:fs";
import {join} from "node:path";
const baseDir=process.argv[2];const read=name=>readFileSync(join(baseDir,name),"utf8").replaceAll("\r\n","\n");
const json=name=>JSON.parse(read(name));
const gram=name=>read(name).split("\n").filter(l=>l&&!l.startsWith("#")).map(l=>l.split(":")[0]);
const lowerTables={4:[],5:[],6:[],7:[]};
for(const folder of ["lower-direct","seven-root-direct"]){
 for(const p of readdirSync(join(baseDir,folder)).filter(p=>p.endsWith(".pack"))){
  const n=folder==="lower-direct"?parseInt(p.split("-")[1]):7;let r=-1;
  for(const row of read(folder+"/"+p).trim().split("\n")){if(row.startsWith("#")){r=+row.slice(1);lowerTables[n][r]=[];}else lowerTables[n][r].push(row);}
 }
}
const upperWords=gram("anchored-five-hue.gram"),fourWords=gram("four-hue-seven.gram");
const sources=[...new Set([...read("six-pin-pair-direct/sources.txt").trim().split("\n"),"000112013312233201123",...upperWords])];
const roots=json("seven-anchor-word-banks.json").seven;
const oldPositive={4:json("lower-star-lifts/four-site-orbits.json")["4"].targets.slice(0,-1),5:json("lower-star-lifts/stage-4-4.json").targets.slice(0,269),6:json("six-pin-banks.json").map(z=>z.base),7:roots.map(z=>z.word)};
const check=(function ({roots,oldPositive,low5,sources,lowerTables,upperIndex,upperWords,onlyRoot}) {
const L=7,K=5,R=78125,range=n=>Array.from({length:n},(_,i)=>i),pow5=[1,5,25,125,625,3125,15625,78125],pow4=[1,4,16,64,256,1024,4096],rank=(n,i,j)=>{if(i>j)[i,j]=[j,i];return i*(2*n-i-1)/2+j-i-1},edges=Array.from({length:9},(_,n)=>range(n).flatMap(i=>range(n).slice(i+1).map(j=>[i,j])));
const arity=w=>(1+Math.sqrt(1+8*w.length))/2,maxHue=w=>1+Math.max(...w.split('').map(Number)),perm=a=>a.length?a.flatMap((x,i)=>perm(a.filter((_,j)=>i!==j)).map(p=>[x,...p])):[[]];
const sub=(n,k)=>{let o=[];function C(p,j){if(p.length===k){o.push(p);return}for(let i=j;i<n;i++)C([...p,i],i+1)}C([],0);return o};
const sourceID=new Map(sources.map((w,i)=>[w,i])),spec=sources.map(w=>[arity(w),maxHue(w)]),unpack=(v,n)=>range(n).map(i=>Math.floor(v/16**i)%16),pack=vs=>vs.reduceRight((a,v)=>16*a+v,0);
const decomp=Array.from({length:8},(_,i)=>range(R).map(s=>Math.floor(s/pow5[i])%5));
function normalize(v,k){let by=Array(k).fill(-1),from=[],key=0;for(const z of v){if(by[z]<0){by[z]=from.length;from.push(z)}key=k*key+by[z]}return[key,from,by]}
const signed5=new Map();for(const word of low5){const id=sourceID.get(word),source=word.split('').map(Number);if(id===undefined)throw Error('no signed five');
 for(const p of perm(range(5))){const inv=[];p.forEach((v,i)=>inv[v]=i);const [key,,by]=normalize(edges[5].map(([i,j])=>source[rank(5,inv[i],inv[j])]),5);if(!signed5.has(key))signed5.set(key,[id,p,by.slice(0,maxHue(word))]);}}
const tab={};for(const[n,r]of Object.entries(lowerTables)){tab[n]=r.map(z=>z.map(row=>row.split('/').map(v=>parseInt(v,36))))}
function smaller(w,n){
  const [key,init]=normalize(w,5);if(init.length>4)return null;
  let P=range(n),H=init.concat(range(5).filter(v=>!init.includes(v))).slice(0,4),r=0;
  for(let m=4;m<=n;m++){const inv=Array(5);H.forEach((v,i)=>inv[v]=i);
    let raw=0;if(m===4){edges[4].forEach(([i,j],a)=>{raw+=pow4[a]*inv[w[rank(n,P[i],P[j])]]})}else for(let i=0;i<m-1;i++)raw+=pow4[i]*inv[w[rank(n,P[i],P[m-1])]];
    const row=tab[m][r][raw],z=row[0],nn=z<0?spec[-z-1][0]:m,k=z<0?spec[-z-1][1]:maxHue(oldPositive[m][z]);const vs=unpack(row[1],nn).map(i=>P[i]),hs=unpack(row[2],k);
    if(z<0)return [-1-z,vs,hs.map(x=>H[x])];
    const seen=new Set(hs);for(let c=0;c<4;c++)if(!seen.has(c))hs.push(c);
    P=vs.concat(P.slice(m));H=hs.map(x=>H[x]);r=z;
  }
  return null;
}
let leafRows=new Map();for(const s of upperIndex.split('\n')){if(!s||s[0]==='#')continue;const [key,n,,who,ps,cs]=s.split(/\s+/);if(n!=='8')continue;const [r,code]=key.split('/');let id=sourceID.get(upperWords[+who]);let p=unpack(parseInt(ps,36),6),c=unpack(parseInt(cs,36),spec[id][1]);let rows=leafRows.get(+r)??[];rows.push([parseInt(code),id,p,c]);leafRows.set(+r,rows)}
let output=[],report=[];for(const [r,root] of roots.entries()){if(onlyRoot!==undefined&&r!==onlyRoot)continue;const base=root.word.split('').map(Number),kept=new Set(root.one.map(s=>parseInt(s))),state=new Int32Array(R).fill(-1),witness=[],keys=new Map(),baseFreq=Array(5).fill(0);base.forEach(c=>baseFreq[c]++);let counts={raw:R,kept:0,heavy:0,signed:{},rules:0,covered:0,lowScan:0};
 function mark(vs,hs,orig,id){const subset=vs.filter(v=>v<7).sort((a,b)=>a-b);let mask=0,tail=0,pad=0;
   for(let p=0;p<subset.length;p++){let i=subset[p];mask|=1<<i;tail+=pow5[p]*orig[i];pad+=pow5[i]*orig[i]}
   const key=mask*R+tail;if(keys.has(key))return;
   const m=spec[id][0],k=spec[id][1],src=sources[id];
   if(!vs.includes(7)||vs.length!==m||hs.length!==k||new Set(vs).size!==m||new Set(hs).size!==k||Math.max(...vs)>=8||Math.max(...hs)>=5)throw Error('unordered maps '+[r,id,vs,hs]);
   for(let t=0;t<src.length;t++){const [a,b]=edges[m][t],i=vs[a],j=vs[b];let c=(i===7?orig[j]:j===7?orig[i]:base[rank(7,i,j)]);if(c!==hs[+src[t]])throw Error('bad cylinder '+[r,id,vs,hs,t,orig])}
   const pos=witness.length,free=range(7).filter(i=>!(mask>>i&1));let fresh=0;
   function expand(j,u){if(j===free.length){if(state[u]===-1){state[u]=pos;fresh++}return}for(let c=0;c<5;c++)expand(j+1,u+c*pow5[free[j]])}
   expand(0,pad);if(!fresh)return;
   keys.set(key,pos);witness.push([mask,tail,id,pack(vs),pack(hs)]);
 }
 for(const p of sub(7,3)){let a=base[rank(7,p[0],p[1])];if(a!==base[rank(7,p[0],p[2])]||a!==base[rank(7,p[1],p[2])])continue;let orig=Array(7).fill(0);p.forEach(i=>orig[i]=a);mark([...p,7],[a],orig,sourceID.get('000000'))}
 for(const p of sub(7,4)){const pp=[...p,7],orig=Array(7).fill(0);
  for(let z=0;z<625;z++){p.forEach((i,j)=>orig[i]=decomp[j][z]);const color=edges[5].map(([i,j])=>j===4?orig[p[i]]:base[rank(7,p[i],p[j])]);const [key,from]=normalize(color,5),b=signed5.get(key);if(b){mark(b[1].map(i=>pp[i]),b[2].map(c=>from[c]),orig,b[0])}}
 }
 for(const [s,id,ps,hs] of leafRows.get(r)??[]){const orig=range(7).map((_,i)=>decomp[i][s]);mark(ps,hs,orig,id)}
 let remain5=0;const windows=[5,6].map(t=>sub(7,t).map(pp=>{let a=[...pp,7];return [a,edges[t+1].map(([i,j])=>[a[i],a[j]])]}));
 for(let raw=0;raw<R;raw++){if(kept.has(raw)){counts.kept++;continue}const orig=range(7).map((_,i)=>decomp[i][raw]);
    const freq=baseFreq.slice();orig.forEach(c=>freq[c]++);if(freq.some(v=>v>13)){counts.heavy++;continue}
    if(state[raw]===-1){counts.lowScan++;let found=false;
      for(const group of windows){for(const [pp,plan]of group){const w=plan.map(([i,j])=>j===7?orig[i]:base[rank(7,i,j)]);
        const signed=smaller(w,pp.length);if(signed){mark(signed[1].map(i=>pp[i]),signed[2],orig,signed[0]);found=true;break}}
       if(found)break}
      if(!found||state[raw]<0)throw Error('uncovered '+[r,raw]);}
    const id=witness[state[raw]][2],n=spec[id][0];counts.signed[n]=(counts.signed[n]||0)+1;
 }
 counts.rules=witness.length;counts.covered=R-counts.heavy-counts.kept;
 output.push([r,witness]);report.push(counts);
}
return {output,report}
});
const result=check({roots,oldPositive,low5:[...new Set([...fourWords,...upperWords].filter(w=>w.length===10))],sources,lowerTables,upperIndex:read("anchored-inclusions.pack"),upperWords});
const counts={raw:0,kept:0,heavy:0,signed:{},rules:0,covered:0,lowScan:0};
for(const q of result.report){for(const key of Object.keys(counts))if(key!=="signed")counts[key]+=q[key];for(const [n,amount]of Object.entries(q.signed))counts.signed[n]=(counts.signed[n]||0)+amount;}
for(let i=0;i<result.output.length;i+=6){const name="roots-"+i+"-"+(i+5)+".pack";
 const body=result.output.slice(i,i+6).flatMap(([r,rs])=>rs.map(row=>[r,...row].map(c=>c.toString(36)).join("/"))).join("\n")+"\n";
 if(process.argv[3]){mkdirSync(process.argv[3],{recursive:true});writeFileSync(join(process.argv[3],name),body);}else if(read("seven-star-direct/"+name)!==body)throw Error("stored partial-star order differs: "+name);
}
if(read("seven-star-direct/sources.txt")!==sources.join("\n")+"\n")throw Error("source words differ");
console.log(JSON.stringify(counts,null,2));
