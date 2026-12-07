function equality274(words,tsv,cases,lo=0,hi=Infinity) {
 const flags=tsv.trimEnd().split('\n').map(x=>x.split('\t')).filter(x=>x[7]),tri=[],ix=x=>31-Math.clz32(x),pc=new Uint8Array(32768);
 for(let s=1;s<32768;s++)pc[s]=pc[s>>1]+(s&1);for(let i=0;i<15;i++)for(let j=i+1;j<15;j++)for(let k=j+1;k<15;k++)tri.push([i,j,k]);
 const ds=words.map(w=>{const deg=new Uint8Array(15),L=Array.from({length:15},()=>new Uint16Array(15));tri.forEach(([a,b,c],k)=>{if(w[k]!=='1')return;deg[a]++;deg[b]++;deg[c]++;L[a][b]|=1<<c;L[b][a]|=1<<c;L[a][c]|=1<<b;L[c][a]|=1<<b;L[b][c]|=1<<a;L[c][b]|=1<<a;});return {deg,L};});
 const totals={flags:0,spokeLayouts:0,neighbourSets:0,viablePairs:0,subsets:0,possible:0},hits=[];
 for(let k=lo;k<Math.min(hi,flags.length);k++){totals.flags++;const x=flags[k],o=+x[0],v=+x[1],T=+x[2],W=32767^(1<<v),{deg,L}=ds[o];
 if(pc[T]!==6||+x[3]!==0)throw Error('wrong equality flag');
 for(const {row,sets} of cases){const [q,d,f,h,b,U,V,a,z]=row;if(h||z!==20||274-deg[v]!==d)continue;
 for(const set of sets){const [j,t,s]=set.split(',').map(Number);if(j!==a-14||t!==6)continue;
 for(let S=W;S;S=(S-1)&W){if(pc[S]!==j||pc[T&S]!==s)continue;const Y=W^S,budget=new Int8Array(15);let must=0,available=b===2?Y&~T:b===1?W&~(S&T):W,ok=true;
 for(let m=S;m;m&=m-1){const i=m&-m;budget[ix(i)]=deg[ix(i)]-49+1+Number(!!(i&T))-j;if(budget[ix(i)]<0){must|=i;if(budget[ix(i)]<-1||!(available&i))ok=false;}}
 if(!ok||pc[must]>f||pc[available]<f)continue;totals.spokeLayouts++;const choices=available^must;
 for(let XX=choices;;XX=(XX-1)&choices){const X=XX|must;if(pc[X]===f)checkX();if(!XX)break;
 function checkX(){totals.neighbourSets++;const cap=budget.slice(),forced=new Uint16Array(15);let forcedTotal=0,rigid=0;
 for(let n=S;n;n&=n-1){const i=n&-n,a=ix(i);if(X&i){cap[a]++;forced[a]=L[v][a]&Y&X;}if(pc[forced[a]]>cap[a])return;forcedTotal+=pc[forced[a]];if(pc[forced[a]]===cap[a])rigid|=i;}
 const E=[],YY=[];for(let m=Y;m;m&=m-1){const p=m&-m,a=ix(p);YY.push(p);for(let n=m^p;n;n&=n-1){const e=p|(n&-n),C=L[a][ix(n&-n)];if((e&X)===e&&(C&(1<<v)))continue;let ok=true;for(let zz=C&rigid;zz;zz&=zz-1)if(!(e&forced[ix(zz&-zz)])){ok=false;break;}if(ok)E.push(e);}}
 const delta=q-274-f-j*(14-j);if(E.length-forcedTotal<delta)return;
 const needY=new Int8Array(15);for(const p of YY){let count=0,lost=0;for(const e of E)if(e&p)count++;for(let n=S;n;n&=n-1)if(forced[ix(n&-n)]&p)lost++;needY[ix(p)]=64-j-deg[ix(p)]-1-Number(!!(T&p))-Number(!!(X&p));if(count-lost<needY[ix(p)])return;}
 totals.viablePairs++;
 // Enumerate the actual within-Y link, then find the minimum cross deletions independently in each row.
 function find(C,at){if(C.length+E.length-at-forcedTotal<delta)return;if(at!==E.length){find(C,at+1);C.push(E[at]);find(C,at+1);C.pop();return;}
 totals.subsets++;const Cset=new Set(C);for(const p of YY){let c=0;for(const e of C)if(e&p)c++;if(c<needY[ix(p)])return;}
 for(const e of C){const a=e&-e,b=e^a;for(let n=L[ix(a)][ix(b)]&Y;n;n&=n-1){const z=n&-n;if(z>b&&Cset.has(a|z)&&Cset.has(b|z))return;}}
 let missing=0;for(let n=S;n;n&=n-1){const i=n&-n,a=ix(i),edges=C.filter(e=>!(e&forced[a])&&(L[ix(e&-e)][ix(e^(e&-e))]&i)),base=pc[forced[a]],cap1=cap[a]-base;
 let best=cap1+1;function cover(es,cost){if(!es.length){best=Math.min(best,cost);return;}if(cost>=Math.min(best,cap1))return;const e=es[0],p=e&-e;cover(es.filter(x=>!(x&p)),cost+1);cover(es.filter(x=>!(x&(p^e))),cost+1);}
 cover(edges,0);if(best>cap1)return;missing+=base+best;if(C.length-missing<delta)return;}
 totals.possible++;if(hits.length<2000)hits.push([k,o,v,T,S,X,q,f,b,C.slice()]);
 }find([],0);
 }}
 }}}}return {totals,hits};
}
const fs=require('node:fs'),path=require('node:path');const loadText=p=>fs.readFileSync(path.join(__dirname,p),'utf8');
const words=loadText('ordinary274.txt').trim().split(/\s+/);const flags=loadText('../../prescribed-seventeen/mark14-equality/flags-274.tsv');const rows=JSON.parse(loadText('profiles.json')).filter(r=>r.row[0]===333);if(rows.some(r=>r.sets.some(k=>Number(k.split(',')[0])!==r.row[7]-14)))throw Error('blank u-spoke');const result=equality274(words,flags,rows);if(result.totals.flags!==146||result.totals.subsets!==550||result.totals.possible!==0)throw Error('equality');console.log(JSON.stringify(result.totals));
