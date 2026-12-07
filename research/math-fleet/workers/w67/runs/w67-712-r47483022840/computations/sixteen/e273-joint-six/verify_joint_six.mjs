import {readFileSync} from "node:fs";
import {gunzipSync} from "node:zlib";
import {createHash} from "node:crypto";

function sixOrdinary(words){
 const pop=new Uint8Array(32768);for(let s=1;s<32768;s++)pop[s]=1+pop[s&(s-1)];const first=x=>31-Math.clz32(x&-x),N=15,full=32767;
 let dist=Array(16).fill(0),eligible=[],rowTotal=0,compatible=Array(16).fill(0),col=[],digits=[];
 function domains(word){const lk=Array.from({length:N},()=>new Uint16Array(N));for(let i=0,t=0;i<N;i++)for(let j=i+1;j<N;j++)for(let k=j+1;k<N;k++)if(word.charCodeAt(t++)===49){lk[i][j]|=1<<k;lk[i][k]|=1<<j;lk[j][i]|=1<<k;lk[j][k]|=1<<i;lk[k][i]|=1<<j;lk[k][j]|=1<<i;}const rs=Array.from({length:N},()=>[]);for(let i=0;i<N;i++){function visit(s,need,r){if(!need){rs[i].push(r);return;}while(pop[s]>=need){let l=s&-s,j=first(l);s-=l;visit(s&~lk[i][j],need-1,r|l);}}visit(full^(1<<i),6,0);}return rs;}
 for(let j=0;j<words.length;j++){let rs=domains(words[j]),n=rs.filter(a=>a.length).length;dist[n]++;rowTotal+=rs.reduce((s,a)=>s+a.length,0);{if(n>=5)eligible.push(j);const ids=rs.map((v,i)=>v.length?i:-1).filter(x=>x>=0);let best=0;const chosen=[];function go(k){if(chosen.length+ids.length-k<=best)return;if(k===ids.length){best=chosen.length;return;}const v=ids[k];for(const row of rs[v]){if(chosen.every(([u,r])=>!((row&(1<<u))&&(r&(1<<v))))){chosen.push([v,row]);go(k+1);chosen.pop();}}go(k+1);}go(0);digits.push(best);compatible[best]++;if(best>=3)col.push([j,best]);}}
 return {dist,rowTotal,compatible,digits:digits.join("")};
}

function sixSecond(words){
 const N=15,full=32767,pop=new Uint8Array(32768);for(let z=1;z<=full;z++)pop[z]=1+pop[z&(z-1)];const dist=Array(16).fill(0),compatible=Array(16).fill(0),digits=[];let rowTotal=0,sevens=0,compatiblePairs=0,triples=0;
 for(const word of words){if(word.length!==455)throw Error("word length");let codegr=Array.from({length:N},()=>new Uint16Array(N));for(let i=0,t=0;i<N;i++)for(let j=i+1;j<N;j++)for(let k=j+1;k<N;k++)if(word[t++]==="1"){codegr[i][j]|=1<<k;codegr[i][k]|=1<<j;codegr[j][k]|=1<<i;}
  const row=[],centre=[];let cset=0;
  function extend(next,depth,mask,C){if(depth===6){for(let W=C;W;W&=W-1){const low=W&-W,c=31-Math.clz32(low);row.push(mask);centre.push(c);cset|=low;let extra=full&~(mask|low);
   for(let t=mask;t;t&=t-1){const j=31-Math.clz32(t&-t);extra&=~codegr[Math.min(j,c)][Math.max(j,c)];}if(extra)sevens++;}return;}
   const last=N-(6-depth);for(let i=next;i<=last;i++){let cc=C&~(1<<i);for(let t=mask;t&&cc;t&=t-1){let j=31-Math.clz32(t&-t);cc&=~codegr[j][i];}if(cc)extend(i+1,depth+1,mask|(1<<i),cc);}}
  extend(0,0,0,full);
  dist[pop[cset]]++;rowTotal+=row.length;let mx=row.length?1:0,edges=[];function compat(i,j){return centre[i]!==centre[j]&&(!((row[i]>>centre[j])&1)||!((row[j]>>centre[i])&1));}
  for(let i=0;i<row.length;i++)for(let j=i+1;j<row.length;j++)if(compat(i,j)){edges.push([i,j]);mx=2;compatiblePairs++;}
  for(const [i,j]of edges)for(let k=j+1;k<row.length;k++)if(compat(i,k)&&compat(j,k)){triples++;mx=3;}
  compatible[mx]++;digits.push(mx);
 }
 return {dist,rowTotal,compatible,digits:digits.join(""),sevens,compatiblePairs,triples};
}

function gitBlob(data) {
  return createHash("sha1").update("blob " + data.length + "\0").update(data).digest("hex");
}
const gz = readFileSync(process.argv[2]);
if (gitBlob(gz) !== "867edc6ce551acdcaf65df8412b755c89551928a") throw Error("compressed roster");
const raw = gunzipSync(gz);
if (createHash("sha256").update(raw).digest("hex") !== "2e505ce8cc8c99020d39d00fd2c5756170f1af438693b98208d7cc790c11a31f") throw Error("ordinary roster");
const words = raw.toString("ascii").trim().split("\n");
const first = sixOrdinary(words), second = sixSecond(words);
for (const k of ["dist","rowTotal","compatible","digits"]) {
  if (JSON.stringify(first[k]) !== JSON.stringify(second[k])) throw Error("independent census " + k);
}
const digits=Buffer.from(first.digits+"\n");
if (!digits.equals(readFileSync(new URL("./per-class-maxima.txt", import.meta.url)))) throw Error("class vector");
console.log(JSON.stringify({types:words.length,all_six_rows:first.rowTotal,eligibility_histogram:first.dist,simultaneous_histogram:first.compatible,seven_row_extensions:second.sevens,compatible_six_pairs:second.compatiblePairs,compatible_six_triples:second.triples,per_class_maximum_git_blob:gitBlob(digits)},null,2));
