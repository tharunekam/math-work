// Run: node two-small-exception-pairs.mjs two-exception-primitive-characteristics.json two-exception-localized-fibers.json two-exception-prime-support.json two-exception-census.json at-least-two-exceptional.json coupled-ternary-towers.json doubled-prime-power-towers.json
import {readFileSync} from 'node:fs';
function pairBox(p1,T1,p2,T2,census,one,tern,odd,binary,extra){
 const S=1n<<60n,ceil=(a,b)=>(a+b-1n)/b,gcd=(a,b)=>b?gcd(b,a%b):a;
 if(extra&&(String(p1)!=='107'||T1!==72||String(p2)!=='41'||T2!==40))throw Error('unsupported separated fiber pair');
 const o1=T1/gcd(T1,12),o2=T2/gcd(T2,12),O=o1*o2/gcd(o1,o2),B=O&-O,L=Math.max(4,B),ps=[3,7,23];let rem=O/B;const axes=[];
 for(const [q,info,idx] of [[3,{...tern.joint,den:6561},1],[5,odd.joint[0],2],[7,odd.joint[1],3]]){let u=1;while(rem%q===0){rem/=q;u*=q}if(u>1)axes.push([q,u,info,BigInt(census.survival[idx])])}
 if(rem!==1||axes.length>2)throw Error('unsupported joint small grid');
 const [q,u,info1,s1]=axes[0]??[1,1,null,S],[z,v,info2,s2]=axes[1]??[1,1,null,S],U=u*u,V=v*v,vm=(1n<<BigInt(V))-1n;
 function fib(n,p){const f=[0n,1n];for(let i=2;i<12*n;i++)f.push((f[i-1]+f[i-2])%p);return f}
 const a=BigInt(p1),b=BigInt(p2),f1=fib(O,a),f2=fib(O,b),low=ps.map(p=>fib(L,BigInt(p))),options=Array.from({length:483},(_,j)=>[j%3,Math.floor(j/3)%7,Math.floor(j/21)]);
 const counts=new Uint8Array(65536);for(let i=1;i<65536;i++)counts[i]=counts[i>>1]+(i&1);
 function pop(m){let n=0;while(m){n+=counts[Number(m&65535n)];m>>=16n}return n}
 const tables=[0,1].map(()=>({singleA:new Map,singleB:new Map,joint:new Map,allowed:options.map(()=>0n)}));
 const upd=(map,key,bit)=>map.set(key,(map.get(key)??0n)|bit),stats=[0,0,0],bits=Array.from({length:U*V},(_,i)=>1n<<BigInt(i));
 for(let h=0;h<6;h++)for(let g=0;g<6;g++){if(h%3===0&&g%3===0)continue;const ci=6*h+g,par=Number((h%3)*(g%3)!==0),t=tables[par];
  const mu=info1?Number(ceil((s1+BigInt(info1.cells[ci][0]-info1.lower)*S/BigInt(info1.den))*BigInt(U),S)):1;
  const mv=info2?Number(ceil((s2+BigInt(info2.cells[ci][0]-info2.lower)*S/BigInt(info2.den))*BigInt(V),S)):1;
  const mem=new Map;function supported(mask){if(mem.has(mask))return mem.get(mask);let ans=false;
   if(pop(mask)>=mu*mv){if(U===1||V===1)ans=true;else{const rows=[];for(let i=0;i<U;i++){const cs=mask>>BigInt(i*V)&vm;if(pop(cs)>=mv)rows.push(cs)}
    function go(j,k,x){if(k===0)return true;for(let i=j;i+k<=rows.length;i++){const y=x&rows[i];if(pop(y)>=mv&&go(i+1,k-1,y))return true}return false}
    ans=go(0,mu,vm)}}
   mem.set(mask,ans);return ans
  }
  function trueSolo(mask,axis){if(!supported(mask))return false;if(!extra)return true;
 const q=axis===0?3:5,Q=q===3?81:125,N=Q*Q,ss=BigInt(census.survival[axis+1]),info=axis===0?tern.joint:odd.joint[0],charge=ceil(BigInt(info.lower)*S,BigInt(N))-ss;
 let bare=0;if(axis===0){for(let i=0;i<9;i++)if(((mask>>BigInt(i*25))&1n)!==0n)bare|=1<<i}else{for(let j=0;j<25;j++)if((mask>>BigInt(j))&1n)bare|=1<<j}
 const row=extra[axis].find(x=>x[0]===ci)[1].find(x=>x[0]===bare);return !row||BigInt(row[1])*S/BigInt(N)<=charge}
  const ag=Array.from({length:B*B},()=>new Map),bg=Array.from({length:B*B},()=>new Map),by1=Array.from({length:O},(_,k)=>f1[2*g+12*k]**2n%a),by2=Array.from({length:O},(_,k)=>f2[2*g+12*k]**2n%b);
  for(let i=0;i<O;i++)for(let j=0;j<O;j++){const bin=(i%B)*B+j%B,index=((i%u)*u+j%u)*V+(i%v)*v+j%v,r1=String((f1[2*h+12*i]+by1[j])%a),r2=String((f2[2*h+12*i]+by2[j])%b);upd(ag[bin],r1,bits[index]);upd(bg[bin],r2,bits[index])}
  const lift=Array(B*B).fill(0n);for(let i=0;i<L;i++)for(let j=0;j<L;j++){const bit=1n<<BigInt((ci*L+i)*L+j);lift[(i%B)*B+j%B]|=bit;const vals=ps.map((p,k)=>Number((low[k][2*h+12*i]+low[k][2*g+12*j]**2n)%BigInt(p)));
   for(let k=0;k<options.length;k++)if(options[k].every((a,j)=>a!==vals[j]))t.allowed[k]|=bit}
  for(let k=0;k<B*B;k++){const A=[],B0=[];for(const [key,mask] of ag[k]){if(trueSolo(mask,0))upd(t.singleA,key,lift[k]);else A.push([key,mask,pop(mask)])}for(const [key,mask] of bg[k]){if(trueSolo(mask,1))upd(t.singleB,key,lift[k]);else B0.push([key,mask,pop(mask)])}
   if(!extra)for(const [ar,am,n] of A)for(const [br,bm,m] of B0)if(n+m>=mu*mv){stats[0]++;if(supported(am|bm)){stats[1]++;upd(t.joint,ar+'|'+br,lift[k])}}
  }
 }
 const results=tables.map((t,k)=>{const caps=options.map((_,j)=>Number(ceil(BigInt(16*L*L)*(BigInt(one.dyadic_survival[k])+BigInt(binary[k][j]-1112)*S/4096n),S))),minimum=Math.min(...caps);
  const J=Math.max(16,L),lowps=[3,7,23,47,769,1103,2207,3167],Fbin=lowps.map(p=>fib(J,BigInt(p))),binrows=[];for(let h=0;h<6;h++)for(let g=0;g<6;g++){
   if((h%3===0&&g%3===0)||Number((h%3)*(g%3)!==0)!==k)continue;const ci=6*h+g;for(let i=0;i<J;i++)for(let j=0;j<J;j++)binrows.push([((ci*L+i%L)*L+j%L),...lowps.map((p,v)=>Number((Fbin[v][2*h+12*i]+Fbin[v][2*g+12*j]**2n)%BigInt(p)))])}
  const tail=1112n*S/4096n-BigInt(one.dyadic_survival[k]),tailUnits=Number(tail*BigInt(16*J*J)/S);
  function closed(mask,j){const opt=options[j],maxs=[0,0,0,0,0],freq=lowps.slice(3).map(p=>new Uint16Array(p)),allowed=new Uint8Array(36*L*L);
   for(let i=0;i<allowed.length;i++)if((mask>>BigInt(i))&1n)allowed[i]=1;
   let live=0;for(const v of binrows){if(allowed[v[0]]||opt[0]===v[1]||opt[1]===v[2]||opt[2]===v[3])continue;live++;for(let i=0;i<5;i++){const n=++freq[i][v[i+4]];if(n>maxs[i])maxs[i]=n}}
   return live-maxs.reduce((a,b)=>a+b,0)>tailUnits
  }
  const memo=new Map;function possible(mask){if(memo.has(mask))return memo.get(mask);let viable=-1;if(pop(mask)>=minimum)for(let j=0;j<caps.length;j++)if(pop(mask&t.allowed[j])>=caps[j]&&!closed(mask,j)){viable=j;break}memo.set(mask,viable);return viable}
  const singleA=[...t.singleA].find(([r,m])=>possible(m)>=0),singleB=[...t.singleB].find(([r,m])=>possible(m)>=0);
  const records=[];let total=0;function test(ar,br,extra){const mask=(t.singleA.get(ar)??0n)|(t.singleB.get(br)??0n)|extra,j=possible(mask);if(j>=0){total++;if(records.length<6)records.push([ar,br,j,pop(mask&t.allowed[j]),caps[j]])}}
  for(const [pair,x] of t.joint){const [ar,br]=pair.split('|');test(ar,br,x)}
  for(const ar of t.singleA.keys())for(const br of t.singleB.keys())if(!t.joint.has(ar+'|'+br))test(ar,br,0n);
  return {single_a:singleA?.[0]??null,single_b:singleB?.[0]??null,possible_pairs:total,examples:records,viable:!!(singleA||singleB||total)}
 });
 return {first:[p1,T1],second:[p2,T2],O,B,L,intersection_checks:stats[0],supplemented_cells:stats[1],results}
}
function binaryOutside(pick,census,one,tern,odd,loc3,loc5,lowData,depth){
 const Z=1n<<60n,ceil=(a,b)=>(a+b-1n)/b,core=[3,7,23,47,769,1103,2207,3167],fib=(p,len)=>{const f=[0n,1n];for(let j=2;j<len;j++)f.push((f[j-1]+f[j-2])%p);return f},k=0;
 const valid=Array.from({length:36},()=>[false,false,false,false]);function set(p,r,q,L,initial,loc,level){const f=fib(BigInt(p),12*2*q),N=L*L,survive=BigInt(census.survival[q===3?1:2]),tail=ceil(BigInt(initial.lower)*Z,BigInt(N))-survive;
 for(let h=0;h<6;h++)for(let g=0;g<6;g++){if(!((h%3===0)!==(g%3===0)))continue;const ci=6*h+g,any=new Uint32Array(4),rho=survive+BigInt(initial.cells[ci][0]-initial.lower)*Z/BigInt(N),need=Number(ceil(BigInt(q*q)*rho,Z));
 for(let i=0;i<2*q;i++)for(let j=0;j<2*q;j++)if((f[2*h+12*i]+f[2*g+12*j]**2n)%BigInt(p)===BigInt(r))any[(i%2)*2+j%2]|=1<<((i%q)*q+j%q);
 const masks=new Map(loc.phase_rows.find(x=>x[0]===ci)[1].map(([m,lo])=>[m,lo]));
 for(let b=0;b<4;b++){let hits=0,m=any[b];while(m){hits++;m&=m-1}if(hits>=need&&(!masks.has(any[b])||BigInt(masks.get(any[b]))*Z/BigInt(N)<=tail))valid[ci][b]=true}
 }}
 set(107,21,3,81,tern.joint,loc3);set(41,pick,5,125,odd.joint[0],loc5);
 const rows=[],f=core.map(p=>fib(BigInt(p),192));for(let h=0;h<6;h++)for(let g=0;g<6;g++){if(!((h%3===0)!==(g%3===0)))continue;
 for(let i=0;i<16;i++)for(let j=0;j<16;j++)if(!valid[6*h+g][(i%2)*2+j%2])rows.push(core.map((p,z)=>Number((f[z][2*h+12*i]+f[z][2*g+12*j]**2n)%BigInt(p))))}
 const hist=core.map(p=>new Uint16Array(p)),thresh=Number((1112n*Z/4096n-BigInt(one.dyadic_survival[0]))*4096n/Z),units=[];
 for(let sig=0;sig<483;sig++){const opt=[sig%3,Math.floor(sig/3)%7,Math.floor(sig/21)],live=Uint16Array.from(rows.map((_,i)=>i).filter(i=>opt.every((r,z)=>rows[i][z]!==r)));let best=thresh+1,nodes=0;
 function search(t,remain){nodes++;let total=0,first=0;for(let j=t;j<8;j++){const freq=hist[j];freq.fill(0);let peak=0;for(const i of remain){const a=++freq[rows[i][j]];if(a>peak)peak=a}total+=peak;if(j===t)first=peak}
 if(remain.length-total>=best)return;if(t===3+depth||remain.length===0){best=Math.max(0,remain.length-total);return}const tail=total-first,opts=[];
 for(let r=0;r<core[t];r++)if(hist[t][r]&&remain.length-hist[t][r]-tail<best)opts.push([hist[t][r],r]);opts.sort((a,b)=>b[0]-a[0]);
 for(const [n,r] of opts){if(remain.length-n-tail>=best)break;search(t+1,remain.filter(i=>rows[i][t]!==r))}}
 search(3,live);if(best<=thresh)units.push([sig,best,nodes])}
 return {r2:pick,threshold:thresh,depth,open:units,valid};
}
function highReprice(prior,one){
 const S=1n<<60n,p=73327699969n,J=256,H=1<<17,mask=H-1,ps=[3,7,23];
 const original=one.dyadic.saved_rows.find(r=>r.D===1024),rec=original.details.find(r=>r.s===String(p));
 if(!rec.certified||BigInt(original.saved[0])<=0n)throw Error('unavailable independently charged factor');
 const fib=(P,n)=>{const f=[0n,1n];for(let t=2;t<12*n;t++)f.push((f[t-1]+f[t-2])%P);return f};
 const fine=fib(p,J),low=ps.map(q=>fib(BigInt(q),4)),out=[];
 for(const stage of prior){const a=[];for(const [sig,n] of stage.open){const opt=[sig%3,Math.floor(sig/3)%7,Math.floor(sig/21)],hist=new Uint32Array(H);
 for(let h=0;h<6;h++)for(let g=0;g<6;g++){if(!((h%3===0)!==(g%3===0)))continue;const ci=6*h+g;
 const xs=Array.from({length:J},(_,i)=>Number(fine[2*h+12*i]&BigInt(mask))),ys=Array.from({length:J},(_,j)=>Number(fine[2*g+12*j]**2n%p&BigInt(mask)));
 for(let a=0;a<4;a++)for(let b=0;b<4;b++){if(stage.valid[ci][a%2*2+b%2])continue;
 if(ps.some((q,z)=>Number((low[z][2*h+12*a]+low[z][2*g+12*b]**2n)%BigInt(q))===opt[z]))continue;
 for(let i=a;i<J;i+=4)for(let j=b;j<J;j+=4)hist[(xs[i]+ys[j])&mask]++}
 }
 let peak=0;for(let j=0;j<H;j++)peak=Math.max(peak,hist[j]+hist[(j+Number(p&BigInt(mask)))&mask]);
 const delta=BigInt(rec.cost[0])-BigInt(peak)*S/(16n*BigInt(J)**2n);
 const lower=BigInt(n)*S/4096n-(1112n*S/4096n-BigInt(one.dyadic_survival[0]))+delta;a.push({sig,prior_binary:n,peak,saving:String(delta),guaranteed_outside:String(lower)});
 if(lower<=0n)throw Error('remaining unresolved residue triple')
 }out.push({r41:stage.r2,rows:a})}return out
}
function replay(prior,localized,primitive,census,one,tern,odd){
 const tab=new Map([...one.checked_factorizations,...primitive.rows].map(x=>[x.d,x.exact])),binary=localized.binary_prefix_lower,local3=localized.localized_odd[0],local5=localized.localized_odd[1],scans=[];
 for(const [d,e] of prior.admitted.filter(([a,b])=>b<=150)){if(!prior.complete_supports.includes(d)||!prior.complete_supports.includes(e))throw Error('incomplete prime support');const fits=[],seen=new Set;
 for(const [p,T] of tab.get(d))for(const [q,U] of tab.get(e)){if(p===q)continue;const key=[p,q].sort().join('|');if(seen.has(key))continue;seen.add(key);fits.push(pairBox(p,T,q,U,census,one,tern,odd,binary))}
 scans.push({d,e,fits})}
 const survivors=scans.flatMap(x=>x.fits.filter(f=>f.results.some(t=>t.viable))).map(y=>[y.first[0],y.second[0]]);
 if(JSON.stringify(survivors)!=='[["107","41"]]')throw Error('unexpected exceptional survivor');
 const specific=pairBox('107',72,'41',40,census,one,tern,odd,binary,[local3.phase_rows,local5.phase_rows]);
 if(specific.results.some(t=>t.single_a!==null||t.single_b!==null)||specific.results[1].viable||specific.results[0].possible_pairs!==2||JSON.stringify(specific.results[0].examples.map(x=>x.slice(0,2)).sort())!=='[["21","23"],["21","24"]]')throw Error('unexpected residual signature');
 const outside=[23,24].map(r=>binaryOutside(r,census,one,tern,odd,local3,local5,binary,5)),end=highReprice(outside,one);
 return {input:prior.all[0],checked_pairs:scans.length,checked_prime_pairs:scans.reduce((s,x)=>s+x.fits.length,0),remaining:prior.admitted.length-scans.length,scans,specific,outside,end,admitted:prior.admitted.filter(([a,b])=>b>150)}
}
const fs=process.argv.slice(2).map(f=>JSON.parse(readFileSync(f,'utf8')));console.log(JSON.stringify(replay(...fs),null,2));
