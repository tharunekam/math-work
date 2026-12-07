function clipping(graph,old) {
 const A=[184,240,1376,1345,1283,519,526,2307,668,2400,2076,1664],dim=12,bit=(m,j)=>m>>j&1,
 idx=Array.from({length:dim},(_,j)=>j),vect=f=>idx.map(f),owner=668,flag=graph.flag;
 let independ=[];for(let m=0;m<4096;m++){if(idx.every(j=>!bit(m,j)||!(m&A[j])))independ.push(m)}
 const max=independ.filter(m=>idx.every(j=>bit(m,j)||(m&A[j]))),sub=independ.filter(m=>!(m&~flag)),maxsub=sub.filter(m=>!sub.some(q=>q!==m&&!(m&~q)));
 const rows=idx.map(j=>vect(i=>+(i===j)));for(const m of max)rows.push(vect(i=>2-5*bit(m,i)));
 for(const m of max)if(m!==owner)rows.push(vect(i=>bit(owner,i)-bit(m,i)));
 for(const j of idx)if(!bit(owner,j))rows.push(vect(i=>(bit(flag,j)?1:-1)*(10*bit(owner,i)-3-5*bit(A[j]&owner,i))));
 for(const m of maxsub)rows.push(vect(i=>1-2*bit(owner|m,i)));
 const [a,b]=old.cap.split('/').map(Number),cut=vect(i=>a-b*bit(owner,i)),V=graph.extremeRays,R=V.length,
 signs=V.map(v=>v.reduce((z,x,i)=>z+x*cut[i],0)),act=V.map(()=>0n),inc=rows.map(()=>0n),rbit=rows.map((_,i)=>1n<<BigInt(i)),vbit=V.map((_,i)=>1n<<BigInt(i));
 for(let j=0;j<rows.length;j++)for(let i=0;i<R;i++){const z=rows[j].reduce((s,x,l)=>s+x*V[i][l],0);if(z<0)throw Error('bad old cone');if(!z){act[i]|=rbit[j];inc[j]|=vbit[i]}}
 const all=(1n<<BigInt(R))-1n,edges=new Map(),result=new Map(V.filter((x,i)=>signs[i]>=0).map(v=>[v.join(','),v])),gcd=(a,b)=>b?gcd(b,a%b):a;
 for(let i=0;i<R;i++)if(signs[i]>0)for(let j=0;j<R;j++)if(signs[j]<0){let m=act[i]&act[j],ok=edges.get(m);if(ok===undefined){let original=all,ct=0;for(let k=0;k<rows.length;k++)if(m&rbit[k]){ct++;original&=inc[k];}const half=original&(original-1n);ok=ct>=10&&half!==0n&&(half&(half-1n))===0n;edges.set(m,ok);}if(ok){const n=V[i].map((v,k)=>signs[i]*V[j][k]-signs[j]*v),g=n.reduce(gcd,0),v=n.map(x=>x/g);result.set(v.join(','),v)}}
 const low=[...result.values()].sort((a,b)=>{for(let i=0;i<dim;i++)if(a[i]!==b[i])return a[i]-b[i];return 0});
 if(old.rays!==low.length)throw Error('unexpected low geometry '+low.length);return low;
}

function physicalPrepare(graph,base,old){
 const adj=[184,240,1376,1345,1283,519,526,2307,668,2400,2076,1664],raw=graph.extremeRays,lot=old.lottery,K=lot.length,n=base.length,weights=lot.map(x=>x[0]),sum=x=>x.reduce((a,b)=>a+b,0),T=sum(weights),Q=K*12;
 function hood(y){let a=new Int32Array(12);for(let i=0;i<12;i++)for(let m=adj[i];m;m&=m-1)a[i]+=y[31-Math.clz32(m&-m)];return a}
 function dot(y,z){let r=0;for(let i=0;i<12;i++)r+=y[i]*z[i];return r}
 function greedy(v,S,p){let left=S,y=new Int32Array(12);for(let j of p){y[j]=Math.min(2*v[j],left);left-=y[j];}return y;}
 function output(v,S,rule){let a=greedy(v,S,rule[1]),b=greedy(v,S,rule[2]);return 2500*(dot(a,hood(a))-dot(b,hood(b)))>4*rule[3]*S*S?b:a;}
 let BY=new Int16Array(n*Q),BS=new Uint16Array(n);for(let i=0;i<n;i++){let v=base[i],S=sum(v);BS[i]=S;for(let k=0;k<K;k++)BY.set(output(v,S,lot[k]),i*Q+12*k);}
 return {raw,base,old,lot,K,n,adj,weights,T,Q,sum,greedy,hood,dot,output,BY,BS};
}

function verifyGluing(z,fields,apices){
 const {raw,base,old,lot,K,n,weights,T,Q,sum,output,hood,dot,BY,BS}=z,dim=12,denField=1000n,D=BigInt(old.square_denominator)*127n**2n,W=BigInt(T);
 const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a,rat=(a,b)=>{const d=gcd(a,b);return [a/d,b/d]},safe=x=>{if(!Number.isSafeInteger(x))throw Error('invalid exact integer')};
 const xrows=[],diag=[],negative=[],out=[],seens=new Set(),[c,d]=old.cap.split('/').map(Number),coeff=fields.map(a=>a[0]);let lowTests=0,assignments=0,at40=0,minLow=[1n,1n],minSelf=[1n,1n];
 for(const record of apices){const {id}=record;if(seens.has(id)||!Number.isInteger(id)||!raw[id])throw Error('apex ID');seens.add(id);
 const v=raw[id],s=sum(v),a=v.reduce((p,x,i)=>p+x*(668>>i&1),0);if(d*a<=c*s||5*a>2*s)throw Error('cap');at40+=5*a===2*s;
 const parts=record.terms||[[1,null]],R=sum(parts.map(rr=>rr[0])),ymean=new Float64Array(Q),dmean=new Float64Array(Q),F=record.field||coeff.map(()=>0);
 if(F.length!==coeff.length||F.some(x=>!Number.isSafeInteger(x)))throw Error('field length or value');
 let self=0n;
 for(const [amount,codes]of parts){if(!Number.isSafeInteger(amount)||amount<=0||codes&&codes.length!==K)throw Error('mixture');
 for(let k=0;k<K;k++){let y;if(codes){const code=codes[k],mask=Math.floor(code/13),p=code%13;if(!Number.isSafeInteger(code)||code<0||mask>=4096||mask>>p&1)throw Error('code');y=v.map((x,i)=>2*x*(mask>>i&1));if(p<12)y[p]=s-sum(y);}else y=output(v,s,lot[k]);
 if(sum(y)!==s||Array.from(y).some((x,i)=>!Number.isInteger(x)||x<0||x>2*v[i]))throw Error('half');
 const g=hood(y);self+=BigInt(weights[k])*BigInt(amount)*BigInt(dot(y,g));for(let j=0;j<12;j++){ymean[k*12+j]+=amount*y[j];dmean[k*12+j]+=amount*g[j];}assignments++;}}
 const mass=BigInt(s),pd=BigInt(R),sb=4n*W*pd*mass*mass,ss=F.reduce((p,x,i)=>p+BigInt(coeff[i])*BigInt(x)**2n,0n);
 const selfNumer=(sb-25n*self)*D*denField**2n-sb*ss,selfDen=sb*D*denField**2n;if(selfNumer<=0n)throw Error('apex self '+id);
 const rd=rat(selfNumer,selfDen);diag.push(rd);if(rd[0]*minSelf[1]<minSelf[0]*rd[1])minSelf=rd;
 const correction=new Float64Array(n);if(record.field){const abs=F.reduce((p,x,i)=>p+BigInt(Math.abs(x))*BigInt(coeff[i])*127n,0n);if(abs>9007199254740991n)throw Error('field product bound');for(let h=0;h<F.length;h++)for(let j=0;j<n;j++)correction[j]+=coeff[h]*F[h]*fields[h][1][j];}
 const hi=new Float64Array(Q),lo=new Float64Array(Q);for(let j=0;j<Q;j++){safe(ymean[j]);safe(dmean[j]);let w=weights[Math.floor(j/12)]*dmean[j];safe(w);hi[j]=Math.floor(w/32768);lo[j]=w%32768;}
 for(let j=0;j<n;j++){let H=0,L=0,start=j*Q;for(let l=0;l<Q;l++){H+=hi[l]*BY[start+l];L+=lo[l]*BY[start+l];}safe(H);safe(L);
 const B=4n*W*pd*mass*BigInt(BS[j]),A=25n*(BigInt(H)*32768n+BigInt(L)),num=(B-A)*D*denField-B*BigInt(correction[j]),den=B*D*denField;
 if(num<=0n)throw Error('low-apex '+id+':'+j);lowTests++;if(num*minLow[1]<minLow[0]*den)minLow=[num,den];}
 xrows.push({ymean,dmean,F,mass,pd});
 }
 for(let i=0;i<xrows.length;i++)for(let j=0;j<i;j++){const a=xrows[i],b=xrows[j];let val=0n;for(let k=0;k<K;k++){let z=0n;if(a.pd===1n||b.pd===1n){let r=0;for(let m=12*k;m<12*k+12;m++)r+=a.ymean[m]*b.dmean[m];safe(r);z=BigInt(r);}else for(let m=12*k;m<12*k+12;m++)z+=BigInt(a.ymean[m])*BigInt(b.dmean[m]);val+=BigInt(weights[k])*z;}
 const B=4n*W*a.pd*b.pd*a.mass*b.mass,sc=a.F.reduce((p,x,h)=>p+BigInt(coeff[h])*BigInt(x)*BigInt(b.F[h]),0n),G=(B-25n*val)*D*denField**2n-B*sc,bden=B*D*denField**2n;
 if(G<=0n)negative.push([i,j,...rat(G,bden).map(String)]);}
 return {flag:old.flag,base:base.length,apices:apices.length,on_alpha_two_fifths:at40,assignments,lowTests,minSelf:rat(...minSelf).map(String),minLow:rat(...minLow).map(String),pairs:xrows.length*(xrows.length-1)/2,diag:diag.map(row=>row.map(String)),negative};
}

function checkGroups(r,apices,groups){
const I=new Map(apices.map((q,k)=>[q.id,k])),seen=new Set(),gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a,ret=[];
for(let group of groups){const coef=new Map(),gap=new Map();if(group.ids.length!==group.scale.length||group.ids.length===0)throw Error('bad group');
 for(let p=0;p<group.ids.length;p++){const i=I.get(group.ids[p]),w=group.scale[p];if(i===undefined||coef.has(i)||!Number.isSafeInteger(w)||w<1)throw Error('bad row');coef.set(i,BigInt(w));gap.set(i,r.diag[i].map(BigInt));seen.add(i);}
 let count=0;function subtract(i,j,nom,den){const [a,b]=gap.get(i),x=den*coef.get(i),y=nom*coef.get(j),g=gcd(b,x),t=a*(x/g)+y*(b/g),v=b*(x/g),h=gcd(t,v);gap.set(i,[t/h,v/h]);}
 for(let [i,j,m,d]of r.negative)if(coef.has(i)&&coef.has(j)){count++;subtract(i,j,BigInt(m),BigInt(d));subtract(j,i,BigInt(m),BigInt(d));}
 let least=[1n,1n];for(const [a,b]of gap.values()){if(a<=0n)throw Error('no positive dominance');if(a*least[1]<least[0]*b)least=[a,b];}
 ret.push({higher:group.ids.length,absorbed_nonpositive_pairs:count,minimum_scaled_row:least.map(String)});
}
if(seen.size!==apices.length)throw Error('incomplete hulls');
return {flag:r.flag,lower:r.base,higher:r.apices,on_alpha_two_fifths:r.on_alpha_two_fifths,conditional:apices.filter(q=>q.terms).length,signed_higher:apices.filter(q=>q.field).length,original_half_assignments:r.assignments,lower_higher_tests:r.lowTests,minimum_lower_higher_gap:r.minLow,minimum_self_gap:r.minSelf,higher_pairs:r.pairs,nonpositive_higher_pairs:r.negative.length,groups:ret};
}


import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
const bytes=name=>readFileSync(new URL(name,import.meta.url),'utf8');
const hash=value=>createHash('sha256').update(value).digest('hex');
const lower=JSON.parse(bytes('signed-price-squares.json'));
const lowerEvidence=JSON.parse(bytes('signed-price-squares-replay.json'));
const certificate=JSON.parse(bytes(process.argv[2]||'higher-apex-joins.json'));
const results=[];
for(const statement of certificate){
  const flag=statement.flag,row=lower.find(o=>o.flag===flag),ev=lowerEvidence.find(o=>o.flag===flag);
  const src=bytes('sharp-joins-'+flag+'.json'),graph=JSON.parse(src);
  if(hash(src)!==ev.original_source_sha256||hash(JSON.stringify(row.lottery))!==statement.lottery_sha256||
     hash(JSON.stringify([row.square_denominator,row.signed_squares]))!==statement.square_sha256)throw Error('original source binding');
  const vertices=clipping(graph,row);
  if(hash(JSON.stringify(vertices))!==ev.generator_sha256)throw Error('original clipping binding');
  const fields=row.signed_squares.map(([w,s])=>{
    const z=inflateSync(Buffer.from(s,'base64'));
    if(z.length!==vertices.length)throw Error('field length');
    return [w,new Int8Array(z.buffer,z.byteOffset,z.length)];
  });
  const controls=verifyGluing(physicalPrepare(graph,vertices,row),fields,statement.apices);
  results.push(checkGroups(controls,statement.apices,statement.groups));
}
console.log(JSON.stringify(results,null,2));
