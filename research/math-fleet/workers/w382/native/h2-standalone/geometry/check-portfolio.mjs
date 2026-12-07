/** Verify the entire heterogeneous portfolio and directly recheck each assigned physical profile. */
import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";
import {gunzipSync} from "node:zlib";
import {rightAvail,scope19} from "./exact-right.mjs";

const geometry=[];for(const [n,cap] of [[4,3],[12,8],[18,11],[24,14]])for(let d=1;(n-1)*d<90;d++)for(let a=0;a+(n-1)*d<90;a++)if(a+(n-1)*d>=45)geometry.push({cap,sites:Array.from({length:n},(_,j)=>a+j*d)});
function gate(node){
 const d=node[1],vector=Array(90).fill(0);let cost=0;
 for(const [i,w] of node[0]==='l'?node[2].map(i=>[i,1]):node[2]){const row=geometry[i];cost+=row.cap*w;for(const j of row.sites)vector[j]+=w;}
 const right=vector.slice(45).reduce((z,c)=>z+Math.max(0,d-c),0);
 return {a:vector.slice(0,45),right:vector.slice(45),cost,d,threshold:cost+right-19*d,raw:node};
}

function minProfileTable(g){
 const occ=g.right, levels=[...new Set(occ)].sort((a,b)=>a-b),out=[];
 for(let i=0;i+1<levels.length;i++){let a=0,b=0;for(let k=0;k<45;k++)if(occ[k]<=levels[i]){if(k<32)a|=1<<k;else b|=1<<(k-32);}
 out.push([levels[i+1]-levels[i],a>>>0,b>>>0]);}
 return {base:19*levels.at(-1),cuts:out};
}

function pop(x){x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return (((x+(x>>>4))&0xf0f0f0f)*0x1010101)>>>24;}
function physicalWords(words){const a=new Uint32Array(words.length),b=new Uint32Array(words.length);for(let i=0;i<words.length;i++){a[i]=words[i];b[i]=Math.floor(words[i]/2**32);}return [a,b];}

const shortCaps=[0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14,14,15,15,16,17,17,18,18,18,19,20,20,20,21,21,21,22,22,22,23,23,24];

function maker(words,lowRight,highRight,cap){
 const n=words.length,[lf,lh]=physicalWords(words),mBounds=new Map(),mLevels=new Map();
 function boundRow(id){
  if(mBounds.has(id))return mBounds.get(id);
  const row=geometry[id];let x=0,y=0,z=0,t=0,back=0;
  for(const j of row.sites){if(j<32)x|=1<<j;else if(j<45)y|=1<<(j-32);else if(j<77){z|=1<<(j-45);back++;}else{t|=1<<(j-77);back++;}}
  const rc=shortCaps[back],v=new Uint8Array(n);
  for(let i=0;i<n;i++)v[i]=Math.min(row.cap-pop(x&lf[i])-pop(y&lh[i]),rc,pop(z&lowRight[i])+pop(t&highRight[i]));
  mBounds.set(id,v);return v;
 }
 function level(x,y){
  const k=x+':'+y;if(mLevels.has(k))return mLevels.get(k);
  const v=new Uint8Array(n);
  for(let i=0;i<n;i++){const a=(x&lowRight[i])>>>0,b=(y&highRight[i])>>>0;v[i]=Math.min(19,cap[a&255]+cap[(a>>>8)&255]+cap[(a>>>16)&255]+cap[a>>>24]+cap[b&255]+cap[b>>>8]);}
  if(mLevels.size<16000)mLevels.set(k,v);return v;
 }
 function tryNode(node){
  const g=gate(node),minP=minProfileTable(g),score=new Float64Array(n).fill(minP.base);
  for(const [diff,x,y] of minP.cuts){const v=level(x,y);for(let j=0;j<n;j++)score[j]-=diff*v[j];}
  for(const [id,mul] of node[0]==='l'?node[2].map(i=>[i,1]):node[2]){const v=boundRow(id);for(let j=0;j<n;j++)score[j]-=mul*v[j];}
  const words=new Uint32Array(Math.ceil(n/32));let hits=0;
  for(let j=0;j<n;j++)if(score[j]>0){words[j>>5]|=1<<(j&31);hits++;}
  return {words,hits};
 }
 return {tryNode,n,bounds:mBounds,levels:mLevels};
}

function checkOne(held, pairs, shortTable, cap8) {
 const selected=Array.from({length:45},(_,i)=>Math.floor(held/2**i)%2===1);
 const live=Array.from({length:45},(_,i)=>{
   const j=45+i;
   for(let d=1;3*d<=j;d++) {
     const a=j-3*d;
     if(a+2*d<45 && selected[a]&&selected[a+d]&&selected[a+2*d])return false;
   }
   return true;
 });
 const coefficients=Array(45).fill(0);let upper=0;
 for(const [id,weight] of pairs) {
   const row=geometry[id];
   const front=row.sites.filter(i=>i<45);
   const back=row.sites.filter(i=>i>=45).map(i=>i-45);
   const frontCount=front.filter(i=>selected[i]).length,eligible=back.filter(i=>live[i]).length;
   const bound=Math.min(row.cap-frontCount,shortTable[back.length],eligible);
   if(bound<0)throw Error("Invalid geometric upper bound");
   upper+=weight*bound;
   for(const i of back)coefficients[i]+=weight;
 }
 const cuts=[...new Set(coefficients)].sort((a,b)=>a-b);
 let required=19*cuts[0];
 for(let j=0;j+1<cuts.length;j++){
   let limited=0;
   for(let start=0;start<45;start+=8){
     let mask=0;
     for(let k=0;k<8&&start+k<45;k++)if(live[start+k]&&coefficients[start+k]<=cuts[j])mask|=1<<k;
     limited+=cap8[mask];
   }
   required+=(cuts[j+1]-cuts[j])*Math.max(0,19-limited);
 }
 return required>upper;
}

function read(name){return readFileSync(new URL(name,import.meta.url));}
const observed=JSON.parse(read("./clipped-portfolio.json")), selected=observed.templates;
const catalogue=read("../../../census/population22.u64le");
if(createHash("sha256").update(catalogue).digest("hex")!=="cf25d3078d127dd9d089da067b4fa8ea7e65aacd9eed8bb18eb7717f230101f0")throw Error("Input catalogue mismatch");
const manifest=JSON.parse(read("../../../checker/restored-full22-originals.json")),chosen=[];
for(const range of manifest.ranges){
  const templates=selected.filter(t=>t.range===range.index);
  if(!templates.length)continue;
  const input=range.files.find(p=>p.path.endsWith(".jsonl.gz"));
  const data=read("../../../forest/full22/"+input.path.split("/").at(-1));
  if(createHash("sha256").update(data).digest("hex")!==input.sha256)throw Error("Original forest mismatch");
  const lines=gunzipSync(data).toString("utf8").trimEnd().split("\n");
  for(const t of templates){
    const [held,node]=JSON.parse(lines[t.row]);
    const weights=node[0]==="l"?node[2].map(i=>[i,1]):node[2];
    if(held!==t.seed || JSON.stringify(weights)!==JSON.stringify(t.weights))throw Error("Selected original row mismatch");
    chosen[selected.indexOf(t)]=node;
  }
}
const profiles=catalogue.length/8, oracle=scope19(), cap=new Uint8Array(256);
for(let mask=0;mask<256;mask++){
  for(let held=mask;;held=(held-1)&mask){
    let legal=true;
    for(let d=1;3*d<8;d++)if(held&(held>>d)&(held>>(2*d))&(held>>(3*d)))legal=false;
    if(legal)cap[mask]=Math.max(cap[mask],pop(held));
    if(!held)break;
  }
}
const counts=new Uint32Array(selected.length),fresh=new Uint32Array(selected.length),extra=new Uint32Array(selected.length);
for(let start=0;start<profiles;start+=4096){
  const end=Math.min(profiles,start+4096),n=end-start;
  const words=[],lo=new Uint32Array(n),hi=new Uint32Array(n);
  for(let j=0;j<n;j++){
    const word=catalogue.readBigUInt64LE(8*(start+j)),right=rightAvail(word);
    words.push(Number(word));lo[j]=Number(right&0xffffffffn);hi[j]=Number(right>>32n);
  }
  const domain=maker(words,lo,hi,cap), marked=new Uint8Array(n);
  for(let k=0;k<selected.length;k++){
    const result=domain.tryNode(chosen[k]);counts[k]+=result.hits;
    for(let j=0;j<n;j++){
      if(marked[j]||!(result.words[j>>5]&(1<<(j&31))))continue;
      if(!checkOne(words[j],selected[k].weights,shortCaps,cap))throw Error("Independent physical proof disagrees");
      marked[j]=1;fresh[k]++;
      if(oracle.exists(lo[j]&((1<<22)-1)))extra[k]++;
    }
  }
}
for(let k=0;k<selected.length;k++){
  const t=selected[k];
  if(counts[k]!==t.physical||fresh[k]!==t.fresh||extra[k]!==t.fresh_outside)throw Error("Coverage mismatch");
}
const sum=xs=>xs.reduce((a,b)=>a+b,0);
console.log(JSON.stringify({profiles,templates:selected.length,union:sum(fresh),additional_to_right_only:sum(extra)}));
