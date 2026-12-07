function p18(){const nums=[];for(let u=0;u<=1;u++)for(let t=0;t<=4;t++)for(let l=0;l<=2;l++)for(let D=0;D<=6;D++){const b=4+t-l,h=6+t-D,k=3*t+D-5*l-u,alpha=h-2*b+3;if(k<0||k>4-u||h<0||t+u>4||alpha< -2||!l&&t>1)continue;nums.push({u,d:6+u,t,p:80+t,l,D,k,b,h,alpha,X:t===1&&!l&&!D,Y:!t&&!l&&!D});}
 const extras=nums.filter(v=>v.l+v.D>0),base=nums.filter(v=>!v.l&&!v.D),out=[];
 function rec(idx,list,n7,t,l,D){if(l===2&&D===6){let nh=4-n7,ns=18-list.length-nh,nx=12-t-nh,ny=ns-nx,NX=nx+nh;
 if(nx<0||ny<0||nh<0||NX<2||ny>8||NX+ny<10||list.some(v=>v.alpha<0&&NX>v.b))return;
 let all=list.concat(Array(nx).fill(base.find(x=>x.X&&!x.u)),Array(ny).fill(base.find(x=>x.Y)),Array(nh).fill(base.find(x=>x.X&&x.u)));out.push(all);return;}
 if(idx>=extras.length||list.length>8)return;const v=extras[idx];rec(idx+1,list,n7,t,l,D);if(n7+v.u<=4&&t+v.t<=12&&l+v.l<=2&&D+v.D<=6)rec(idx,list.concat(v),n7+v.u,t+v.t,l+v.l,D+v.D);}
 rec(0,[],0,0,0,0);return out;}

function pair18(x,y){let states=[],deg=d=>[17-d.b-d.d-d.k,d.k],ii=deg(x),jj=deg(y),d=[6,7],Ns=[14,4],sub308=new Set(['4555555566666667','5555555555666677','5555555566666666']);
 for(let ab=0;ab<=1;ab++)for(let ba=0;ba+ab<=1;ba++){let L=ii.map((m,a)=>m-(y.d===d[a]&&ba)),R=jj.map((m,a)=>m-(x.d===d[a]&&ab)),M=Ns.map((n,a)=>n-(x.d===d[a])-(y.d===d[a]));
 const low=L.map((t,j)=>Math.max(0,t+R[j]-M[j])),high=L.map((t,j)=>Math.min(t,R[j]));for(let g=low[0];g<=high[0];g++)for(let k=low[1];k<=high[1];k++){let m=[g,k],D=[];for(let j=0;j<2;j++){for(let t=0;t<M[j]-L[j]-R[j]+m[j];t++)D.push(d[j]);for(let t=0;t<L[j]+R[j]-2*m[j];t++)D.push(d[j]-1);for(let t=0;t<m[j];t++)D.push(d[j]-2);}D.sort((a,b)=>a-b);
 const blank=1-ab-ba,raw=16-g-k-(x.d-1)*ab-(y.d-1)*ba,A=112-(17-x.b)-(17-y.b)+ab+ba;
 for(let h=0;h<=Math.min(x.h,y.h);h++){if(x.X&&h!==y.alpha+2*blank||y.X&&h!==x.alpha+2*blank)continue;let c=raw-h,E=484-x.p-y.p+c,H=38-x.h-y.h+h,F=E-H;if(c<3||H<0||E>335||F>308||2*E+A>756||2*E-H>646||E===335&&A>85||E===334&&(A>88||A===88&&H<=23)||E===333&&A>89||E===332&&A>91)continue;if(F===308&&(A!==88||!sub308.has(D.join(''))||E===334&&D.join('')!=='5555555566666666'||E!==333&&E!==334))continue;
 let legal=true;
 for(let [root,donor,rev,ori]of [[x,y,ba,0],[y,x,ab,1]]){
  const de=donor.p-root.p-c+donor.d-rev,da=root.b-donor.b-ab-ba,df=donor.D-root.D-(c-h)+donor.d-donor.b-rev+blank;
  const q1=de+da,q2=2*de+da;if(df>0||q1>0||q2>0){legal=false;break;}
  const dclone=[];for(let j=0;j<2;j++){const u=ori?R[j]:L[j],v=ori?L[j]:R[j];for(let z=0;z<M[j]-u-v+2*m[j];z++)dclone.push(d[j]);for(let z=0;z<u-m[j];z++)dclone.push(d[j]-1);for(let z=0;z<v-m[j];z++)dclone.push(d[j]+1);}dclone.push(donor.d-rev,donor.d-rev);
  if(q1===0&&(de!==0||da!==0||df!==0||dclone.some(d=>d!==6&&d!==7))){legal=false;break;}
  if(q2===0&&!(de===0&&da===0||de===2&&da===-4&&dclone.every(d=>d===6))){legal=false;break;}
  if(484+de>486||484+de>=485&&112+da>108||484+de===485&&dclone.some(d=>d>7)||484+de===486&&dclone.some(d=>d>6)){legal=false;break;}
 }if(!legal)continue;states.push({ab,ba,g,k,h,E,A,H});}}}return states;}
function one18(list,cache,fastOnly){const classes=new Map;for(let v of list){let key=[v.u,v.t,v.l,v.D].join();if(!classes.has(key))classes.set(key,{v,N:0,key});classes.get(key).N++;}const cl=[...classes.values()];
 for(let [i,X] of cl.entries()){let x=X.v,groups=[],mts=cl.map((z,j)=>z.N-(i===j));for(let [j,Y]of cl.entries()){if(!mts[j]){groups.push([]);continue;}let key=X.key+';'+Y.key;if(!cache.has(key))cache.set(key,pair18(x,Y.v));let S=cache.get(key);if(!S.length)return {reason:'missing',i,j};groups.push(S.map(z=>[z.ab,z.ba*Y.v.u,z.g,z.k,z.h]));}
 const target=[x.d,x.k,5*(17-x.b-x.d-x.k),6*x.k,2*x.h],m=5;for(let v=0;v<m;v++){let lo=0,hi=0;for(let j=0;j<cl.length;j++)if(mts[j]){lo+=mts[j]*Math.min(...groups[j].map(z=>z[v]));hi+=mts[j]*Math.max(...groups[j].map(z=>z[v]));}if(target[v]<lo||target[v]>hi)return {reason:'interval',i,v};}
 if(fastOnly)continue;let features=[];for(let [j,s]of groups.entries())for(let v of s)features.push([...cl.map((_,k)=>+(k===j)).slice(1),...v]);let all=[1,...mts.slice(1),...target];all[0]=17;const r=sep(features.map(v=>[1,...v]),all,17);if(r.zero)return {reason:'dual',i,gap:r.gap,w:r.w};}return {reason:'live'};}
function markedSeven(roles,cache,cap=1e7){
 const sig=v=>[v.u,v.t,v.l,v.D].join('/'),order=roles.slice().sort((a,b)=>b.u-a.u||Math.min(a.k,4-a.k)-Math.min(b.k,4-b.k)||sig(a).localeCompare(sig(b))),a=order,N=18,pop=m=>((m&1)+((m>>1)&1)+((m>>2)&1)+((m>>3)&1)),sizes=Array.from({length:5},(_,k)=>Array.from({length:16},(_,i)=>i).filter(v=>pop(v)===k));
 const table=Array.from({length:18},()=>Array(18)),masks=Array(18).fill(0),out=[0,0,0,0],stats={nodes:0,complete:0,pass:0,truncated:false},samples=[];
 for(let i=0;i<N;i++)for(let j=i+1;j<N;j++){const key=sig(a[i])+';'+sig(a[j]);if(!cache.has(key))cache.set(key,pair18(a[i],a[j]));const states=cache.get(key);let mat=new Int16Array(256);for(let m of sizes[a[i].k])for(let v of sizes[a[j].k]){const c=pop(m&v),ab=i<4?(v>>i)&1:-1,ba=j<4?(m>>j)&1:-1;if(ab===1&&ba===1)continue;let lo=255,hi=-1;for(let z of states)if(z.k===c&&(ab<0||z.ab===ab)&&(ba<0||z.ba===ba)){lo=Math.min(lo,z.h);hi=Math.max(hi,z.h);}if(hi>=0)mat[16*m+v]=1+lo+16*hi;}table[i][j]=mat;}
 function rec(i){stats.nodes++;if(stats.nodes>cap){stats.truncated=true;return;}if(i===N){if(out.some(v=>v!==7))return;stats.complete++;let ll=Array(N).fill(0),uu=Array(N).fill(0);for(let k=0;k<N;k++)for(let j=k+1;j<N;j++){let s=table[k][j][16*masks[k]+masks[j]]-1;ll[k]+=s&15;ll[j]+=s&15;uu[k]+=s>>4;uu[j]+=s>>4;}if(ll.some((v,j)=>v>2*a[j].h||uu[j]<2*a[j].h))return;stats.pass++;if(samples.length<3)samples.push(masks.slice());return;}
 for(let m of sizes[a[i].k]){if(i<4&&(m>>i&1)||i>4&&sig(a[i])===sig(a[i-1])&&m<masks[i-1])continue;let ok=true;for(let j=0;j<i;j++)if(!table[j][i][16*masks[j]+m]){ok=false;break;}if(!ok)continue;for(let j=0;j<4;j++){let d=out[j]+(m>>j&1);if(d>7||d+N-i-1<7){ok=false;break;}}if(!ok)continue;masks[i]=m;for(let j=0;j<4;j++)out[j]+=m>>j&1;rec(i+1);for(let j=0;j<4;j++)out[j]-=m>>j&1;if(stats.truncated)return;}}
 rec(0);return {stats,samples,order:a.map(sig)};}

function census18(){const f=p18(),cache=new Map,counts={},details=[];for(let [i,p]of f.entries()){let q=one18(p,cache,true);if(q.reason==='live'){let x=markedSeven(p,cache,2e6);if(x.stats.truncated)throw Error('incomplete high rows');q={reason:x.stats.pass?'live':'seven',...x.stats};}details.push(q);counts[q.reason]=(counts[q.reason]||0)+1;}return {n:f.length,counts,high:details.reduce((a,v)=>a+(v.pass||0),0),details};}

const r=census18();require('node:assert/strict').deepEqual(r,require('./receipt.json'));console.log(JSON.stringify({n:r.n,counts:r.counts,high:r.high}));
