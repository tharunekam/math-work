import { congruenceLines } from '../projective-grids/balanced-pell-orbits.mjs';
// Fixed-width arithmetic replays the continued fractions modulo each modulus.

function finitePellData(d0,k0,lines,M){
  const d=BigInt(d0),K=BigInt(k0),k=Number(K);let sb=1n<<BigInt(Math.ceil(d.toString(2).length/2));
  for(;;){const v=(sb+d/sb)>>1n;if(v>=sb)break;sb=v}
  const s=Number(sb),rad=Number(d%BigInt(M)),ms=BigInt(M);
  const bitsOf=x=>x<2**32?32-Math.clz32(x):64-Math.clz32(Math.floor(x/2**32));
  const block=2**Math.min(22,49-bitsOf(s));
  if(s>=2**48 || M*M*2>=2**52)throw Error('Exact floating-integer bound');
  let A=s%M,B=1,C=1,E=0,m=s,prev=1,q=Number(d-sb*sb),n=1,limitBits=bitsOf(s);
  while(q!==1 || n%2){
    const a=Math.floor((s+m)/q),mm=a*q-m,qq=prev+a*(m-mm);
    [A,B,C,E]=[((a%M)*A+B)%M,A,((a%M)*C+E)%M,C];
    limitBits+=bitsOf(a);prev=q;q=qq;m=mm;n++;
  }
  const P=A,Q=C;if((BigInt(P)**2n-d*BigInt(Q)**2n-1n)%ms)throw Error("Modular unit norm");limitBits+=k.toString(2).length+2;
  const reps=[{line:-1,step:0,H:k%M,V:0}],meta=[];
  for(const [idx,[m0,z0]]of lines.entries()){
    const mm0=BigInt(m0),z=BigInt(z0),g=k/Math.round(Math.sqrt(Number(mm0)));
    if(!Number.isSafeInteger(g)||BigInt(k/g)**2n!==mm0)throw Error('Invalid line');
    const a0=(sb-z)/mm0;
    if(a0<0n || sb<z)throw Error('Initial reduced line range');
    const pm=a0*mm0+z,qm=(d-pm*pm)/mm0;
    m=Number(pm);q=Number(qm);prev=Number(mm0);
    if(![m,q,prev].every(Number.isSafeInteger)||!q||q<0||q>2*s+1)throw Error('Initial recurrence');
    A=Number((a0%ms+ms)%ms);B=1;C=1;E=0;
    let lo=1,loPrev=0,bits=0,step=1,sig=-1,found=0;
    for(;;){
      if(q===sig){
        const H=(g*((Number(mm0%ms)*A+Number(z%ms)*C)%M))%M,V=g*C%M;
        if((BigInt(H)**2n-d*BigInt(V)**2n-K*K)%ms)throw Error('Modular norm');
        reps.push({line:idx,step,H,V});found++;
      }
      if(bits>limitBits)break;
      const a=Math.floor((s+m)/q),mm=a*q-m,qq=prev+a*(m-mm);
      if(a<1)throw Error('Reduced quotient');
      [A,B,C,E]=[((a%M)*A+B)%M,A,((a%M)*C+E)%M,C];
      const next=lo*a+loPrev;
      if(next>=block){const shift=bitsOf(next)-2;bits+=shift;lo=1;loPrev=0;}
      else{loPrev=lo;lo=next;}
      prev=q;q=qq;m=mm;sig=-sig;step++;
    }
    meta.push({idx,step,found});
  }
  return {M,P,Q,unitSteps:n,limitBits,meta,reps};
}

function projectMany(row,ref,allowed,moduli){
 const d=BigInt(row.D[0]),k=row.X[1]-row.X[0];let rt=1n<<BigInt(Math.ceil(d.toString(2).length/2));
 for(;;){const q=(rt+d/rt)>>1n;if(q>=rt)break;rt=q}
 const S=Number(rt),results=moduli.map(M=>({M,P:0,Q:0,reps:[]}));
 function walk(line,m0,z0,indices){
   const den=BigInt(m0),z=BigInt(z0),g=BigInt(k)/BigInt(Math.round(Math.sqrt(Number(den))));
   const epochs=indices.slice().sort((a,b)=>a-b),stop=epochs.at(-1);
   let p=-z,q=den,first=(rt+p)/q,pm=first*q-p,qm=(d-pm*pm)/q;
   if(first<0n||rt+p<0n)throw Error('Initial line unsupported');
   let m=Number(pm),cur=Number(qm),prev=Number(q);
   const state=moduli.map(M=>[1,0,0,1]);
   let A=Number(first),B=1,C=1,E=0,pos=0;
   for(let step=1;step<=stop;step++){
     const sample=epochs[pos]===step;
     if(A>=4194304||sample){
       for(let v=0;v<moduli.length;v++){
         const M=moduli[v],[a,b,c,e]=state[v],u=A%M,y=B%M,w=C%M,h=E%M;
         state[v]=[(a*u+b*w)%M,(a*y+b*h)%M,(c*u+e*w)%M,(c*y+e*h)%M];
       }
       A=1;B=0;C=0;E=1;
     }
     if(sample){
       for(let v=0;v<moduli.length;v++){
         const res=results[v],M=BigInt(res.M),[a,,c]=state[v].map(BigInt);
         if(line===-2){res.P=Number(a);res.Q=Number(c);if((a*a-d*c*c-1n)%M)throw Error('Unit norm');}
         else{const H=g*(den*a+z*c)%M,V=g*c%M;if((H*H-d*V*V-BigInt(k)**2n)%M)throw Error('Representative norm');res.reps.push({line,step,H:Number(H),V:Number(V)});}
       }
       pos++;if(step===stop)break;
     }
     const a=Math.floor((S+m)/cur),mm=a*cur-m,qq=prev+a*(m-mm);
     if(a<=0 || Math.abs(a*A+B)>=2**53)throw Error('Matrix block bound');
     [A,B,C,E]=[a*A+B,A,a*C+E,C];prev=cur;cur=qq;m=mm;
   }
 }
 walk(-2,1,0,[ref.unitSteps]);
 const groups=new Map;
 for(const r of allowed){
  if(r.line===-1){for(const res of results)res.reps.push({line:-1,step:0,H:k%res.M,V:0});continue;}
  if(!groups.has(r.line))groups.set(r.line,[]);groups.get(r.line).push(r.step);
 }
 for(const [line,steps]of groups)walk(line,ref.lines[line][0],ref.lines[line][1],steps);
 return results;
}

function projectMod(row,data,components){
  const {M,P,Q}=data,mod=BigInt(M),d=Number(BigInt(row.D[0])%mod),a=row.X[0]%M,b=row.X[1]%M;
  const good=new Uint8Array(M);
  let Hx=(a+b)%M,inc=2*a*b%M;
  const test=components.map(m=>{
    const u=BigInt(m),coeff=row.X.map(v=>v%m);
    const vals=row.ds.map(v=>{const f=Number(BigInt(v)%u),pass=new Uint8Array(m);for(let j=0;j<m;j++)pass[f*(j*j%m)%m]=1;return pass});
    return Array.from({length:m},(_,x)=>coeff.every((c,i)=>vals[i][(1+c*x)%m]));
  });
  for(let x=0;x<M;x++){
    if(test.every((tab,i)=>tab[x%components[i]]))good[Hx]=1;
    Hx=(Hx+inc)%M;
  }
  let pp=P,qq=Q,order=1;
  if(d===0 && P*P%M===1) order=P===1?1:2;
  else while(pp!==1||qq!==0){
    [pp,qq]=[(pp*P+(qq*Q%M)*d)%M,(pp*Q+qq*P)%M];
    if(++order>4000000)throw Error('Modular order too large');
  }
  const candidates=[];
  for(const rep of data.reps){
    let H=rep.H,V=rep.V;const ns=[];
    for(let n=0;n<order;n++){
      if(good[H])ns.push(n);
      [H,V]=[(H*P+(V*Q%M)*d)%M,(H*Q+V*P)%M];
    }
    if(ns.length)candidates.push({line:rep.line,step:rep.step,ns});
  }
  return {M,order,goodH:good.reduce((a,b)=>a+b,0),candidates};
}

function residueCompatibility(spectra,seed){
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  const rows=spectra.map(s=>({M:s.M,order:s.order,ns:(s.candidates.find(r=>r.line===seed.line&&r.step===seed.step)?.ns||[]).slice()}));
  if(rows.some(r=>!r.ns.length))return {reject:true};
  for(let pass=0;pass<50;pass++){let diff=0;
    for(const a of rows)for(const b of rows){if(a===b)continue;const d=gcd(a.order,b.order);if(d===1)continue;
      const set=new Set(b.ns.map(x=>x%d));if(set.size===d)continue;
      const next=a.ns.filter(n=>set.has(n%d));diff+=a.ns.length-next.length;a.ns=next;
      if(!next.length)return {reject:true,pass,from:a.M,against:b.M};
    }
    if(!diff)break;
  }
  return {reject:false,rows};
}

const hardFibers={
  25:{squarefree:['898049163','153566406247','137910182595036321261'],local:[8,9,5,7,11],groups:[]},
  42:{squarefree:['9704623683634','3113459','30214947949423430006'],local:[8,9,5,7,11,13],groups:[]},
  43:{squarefree:['1301500313961','3420649','4451975747450380689'],local:[8,9,5,7,11,13],groups:[[59,71,181],[73,729],[41,79,289]]},
  44:{squarefree:['1564140847006','3750031','5865576664638757186'],local:[8,9,5,7,11,13],groups:[[289]]}
};
export function obstructionFor(t,row){
  const plan=hardFibers[t];
  if(!plan||plan.squarefree.join(',')!==row.ds.join(','))return null;
  const d=BigInt(row.D[0]),k=BigInt(row.X[1]-row.X[0]);
  const lines=congruenceLines(d,k),M=plan.local.reduce((a,b)=>a*b,1);
  const data=finitePellData(d,k,lines,M),first=projectMod(row,data,plan.local);
  const spectra=[first];
  if(first.candidates.length&&plan.groups.length){
    const packs=plan.groups.map(xs=>xs.reduce((u,v)=>u*v,1));
    const mapped=projectMany(row,{unitSteps:data.unitSteps,lines},first.candidates,packs);
    for(const [i,components]of plan.groups.entries()){
      const z=mapped[i];
      for(const m of components){
        const seeds=z.reps.map(s=>({...s,H:s.H%m,V:s.V%m}));
        spectra.push(projectMod(row,{M:m,P:z.P%m,Q:z.Q%m,reps:seeds},[m]));
      }
    }
  }
  const unresolved=first.candidates.filter(seed=>!residueCompatibility(spectra,seed).reject);
  if(unresolved.length)throw Error('Unresolved Pell representatives for t='+t);
  return {method:'compact-residue-obstruction',unit_steps:data.unitSteps,unit_bit_bound:data.limitBits,
    lines:lines.length,representatives:data.reps.length,moduli:spectra.map(s=>s.M),
    first_order:first.order,first_H_count:first.goodH,first_survivors:first.candidates.length};
}