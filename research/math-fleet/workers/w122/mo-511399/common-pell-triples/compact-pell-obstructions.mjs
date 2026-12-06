import { congruenceLines } from '../projective-grids/balanced-pell-orbits.mjs';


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

  function integerRoot(v){if(v<=1n)return v;let x=1n<<BigInt(Math.ceil(v.toString(2).length/2));for(;;){const x1=(x+v/x)>>1n;if(x1>=x)return x;x=x1;}}
  for(const [idx,[m0,z0]] of lines.entries()){
    const den=BigInt(m0),z=BigInt(z0),g=K/integerRoot(den);
    if(g*g*den!==K*K)throw Error('Invalid norm line');
    let pm=-z,dm=den,before=0n,aa=1n,bb=0n,cc=0n,ee=1n;
    let step=0,sig=1,found=0;
    function capture(x,y){
      const H=(g*(den*x+z*y)%ms+ms)%ms,V=(g*y%ms+ms)%ms;
      if((H*H-d*V*V-K*K)%ms)throw Error('Norm representative');
      reps.push({line:idx,step,H:Number(H),V:Number(V)});found++;
    }
    do{
      const top=pm+sb+(dm<0n?1n:0n);let a=top/dm;
      if(top%dm!==0n&&(top<0n)!==(dm<0n))a--;
      [aa,bb,cc,ee]=[(aa*a+bb)%ms,aa,(cc*a+ee)%ms,cc];step++;sig=-sig;
      pm=a*dm-pm;before=dm;dm=(d-pm*pm)/before;
      if(dm===BigInt(sig))capture(aa,cc);
      if(step>1024)throw Error('Initial continued fraction did not reduce');
    }while(pm<0n||pm>sb||dm<1n||dm>2n*sb+1n||before<1n||before>2n*sb+1n);
    m=Number(pm);q=Number(dm);prev=Number(before);A=Number((aa+ms)%ms);B=Number((bb+ms)%ms);C=Number((cc+ms)%ms);E=Number((ee+ms)%ms);
    let lo=1,loPrev=0,bits=0;
    while(bits<=limitBits){
      const a=Math.floor((s+m)/q),mm=a*q-m,qq=prev+a*(m-mm);
      if(a<1)throw Error('Reduced quotient');
      [A,B,C,E]=[((a%M)*A+B)%M,A,((a%M)*C+E)%M,C];
      const next=lo*a+loPrev;
      if(next>=block){const shift=bitsOf(next)-2;bits+=shift;lo=1;loPrev=0;}
      else{loPrev=lo;lo=next;}
      prev=q;q=qq;m=mm;sig=-sig;step++;
      if(q===sig)capture(BigInt(A),BigInt(C));
    }
    meta.push({idx,step,found});
  }
  return {M,P,Q,unitSteps:n,limitBits,meta,reps};
}


function projectMany(row,ref,allowed,moduli){
 const d=BigInt(row.D[0]),K=BigInt(row.X[1]-row.X[0]);
 function root(v){if(v<2n)return v;let s=1n<<BigInt(Math.ceil(v.toString(2).length/2));for(;;){const q=(s+v/s)>>1n;if(q>=s)return s;s=q;}}
 const rt=root(d),S=Number(rt),block=Math.min(4194304,2**Math.max(1,48-rt.toString(2).length));
 if(moduli.some(m=>!Number.isSafeInteger(m)||m<2||2*m*m>=2**53))throw Error("Modulus bound");
 const results=moduli.map(M=>({M,P:0,Q:0,reps:[]}));
 function walk(line,den,z,indices){
   const g=K/root(den),epochs=indices.slice().sort((a,b)=>a-b),stop=epochs.at(-1);
   const state=moduli.map(()=>[1,0,0,1]);
   let pos=0,step=0;
   function snapshot(){
     for(const [v,res]of results.entries()){
       const M=BigInt(res.M),[a,,c]=state[v].map(BigInt);
       if(line===-2){res.P=Number(a);res.Q=Number(c);if((a*a-d*c*c-1n)%M)throw Error('Unit norm');}
       else{const H=(g*(den*a+z*c)%M+M)%M,V=(g*c%M+M)%M;if((H*H-d*V*V-K*K)%M)throw Error('Representative norm');res.reps.push({line,step,H:Number(H),V:Number(V)});}
     }
     pos++;
   }
   let pm=-z,dm=den,before=0n;
   do{
     const top=pm+rt+(dm<0n?1n:0n);let a=top/dm;if(top%dm!==0n&&(top<0n)!==(dm<0n))a--;
     for(let v=0;v<moduli.length;v++){const M=moduli[v],m=BigInt(M),h=Number((a%m+m)%m),[A,B,C,E]=state[v];state[v]=[(A*h+B)%M,A,(C*h+E)%M,C];}
     step++;pm=a*dm-pm;before=dm;dm=(d-pm*pm)/before;
     if(epochs[pos]===step)snapshot();if(step===stop)return;
     if(step>1024)throw Error('Initial continued fraction did not reduce');
   }while(pm<0n||pm>rt||dm<1n||dm>2n*rt+1n||before<1n||before>2n*rt+1n);
   let m=Number(pm),cur=Number(dm),prev=Number(before),A=1,B=0,C=0,E=1;
   while(step<stop){
     const a=Math.floor((S+m)/cur),mm=a*cur-m,qq=prev+a*(m-mm);
     if(a<=0||a*A+B>=2**53)throw Error('Matrix block bound');
     [A,B,C,E]=[a*A+B,A,a*C+E,C];prev=cur;cur=qq;m=mm;step++;
     const sample=epochs[pos]===step;
     if(A>=block||sample){
       for(let v=0;v<moduli.length;v++){
         const M=moduli[v],[u,w,y,h]=state[v],e=A%M,f=B%M,j=C%M,k=E%M;
         state[v]=[(u*e+w*j)%M,(u*f+w*k)%M,(y*e+h*j)%M,(y*f+h*k)%M];
       }
       A=1;B=0;C=0;E=1;
     }
     if(sample)snapshot();
   }
 }
 walk(-2,1n,0n,[ref.unitSteps]);
 const groups=new Map;
 for(const r of allowed){
  if(r.line===-1){for(const res of results)res.reps.push({line:-1,step:0,H:Number(K%BigInt(res.M)),V:0});continue;}
  if(r.line>=0 && BigInt(ref.lines[r.line][0])===1n && BigInt(ref.lines[r.line][1])===0n && r.step===ref.unitSteps){for(const res of results){const M=BigInt(res.M);res.reps.push({line:0,step:r.step,H:Number(K*BigInt(res.P)%M),V:Number(K*BigInt(res.Q)%M)});}continue;}
  if(!groups.has(r.line))groups.set(r.line,[]);groups.get(r.line).push(r.step);
 }
 for(const [line,steps]of groups)walk(line,BigInt(ref.lines[line][0]),BigInt(ref.lines[line][1]),steps);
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
  35:[{"squarefree":["2016723","3759128047","7581119992329981"],"local":[167281],"groups":[[23,19,103]]},{"squarefree":["613756033","1501849","921768884405017"],"local":[167281],"groups":[[23,67]]},{"squarefree":["824839707","3759128047","3100678076862962229"],"local":[8,9,5,7,11,13],"groups":[]},{"squarefree":["753078652491","2259235956247","1701382369589706593561277"],"local":[8,9,5,7,11,13],"groups":[[19,37]]},{"squarefree":["1236251199","1384911641179411","4556253115390318581"],"local":[8,9,5,7,11,13],"groups":[]},{"squarefree":["376232448229","553300695637","553983099527415217"],"local":[8,9,5,7,11,13],"groups":[]},{"squarefree":["1128697344687","2304345492811","6921562552997272653"],"local":[8,9,5,7,11,13],"groups":[[19,29,41,67],[97]],"ord":[1,2,0],"field":2},{"squarefree":["505626740391","1384911641179411","1863507524194640299629"],"local":[8,9,5,7,11,13],"groups":[[79,103]]},{"squarefree":["153879071325661","553300695637","226579087706712823753"],"local":[8,9,5,7,11,13],"groups":[]},{"squarefree":["461637213976983","2304345492811","2830919084175884515077"],"local":[8,9,5,7,11,13],"groups":[[31,37,41,73],[79,81,89],[97]]}],
  45:[{"squarefree":["16848360958273","4102649","69122911237097765177"],"local":[8,9,5,7,11,13],"groups":[]},{"squarefree":["16848360958273","92067546209","1551187251071710948337057"],"local":[8,9,5,7,11,13],"groups":[[29,53]]}],
  39:[{"squarefree":["5362572432086","8887048761426","20573180169009196179"],"ord":[0,2,1],"field":1,"local":[8,9,5,7,11,13],"groups":[]},{"squarefree":["5366095804249","2314961","12422302509100069289"],"ord":[0,1,2],"field":0,"local":[2319529],"groups":[[23,53]]},{"squarefree":["5366095804249","176941201","949483436284878963049"],"ord":[0,1,2],"field":0,"local":[2319529],"groups":[]},{"squarefree":["8167197814066978","247490842780318","872575277945803767042031"],"ord":[0,2,1],"field":1,"local":[8,9,5,7,11,13],"groups":[]}],
  25:{squarefree:['898049163','153566406247','137910182595036321261'],local:[8,9,5,7,11],groups:[]},
  42:{squarefree:['9704623683634','3113459','30214947949423430006'],local:[8,9,5,7,11,13],groups:[]},
  43:{squarefree:['1301500313961','3420649','4451975747450380689'],local:[8,9,5,7,11,13],groups:[[59,71,181],[73,729],[41,79,289]]},
  44:{squarefree:['1564140847006','3750031','5865576664638757186'],local:[8,9,5,7,11,13],groups:[[289]]}
};
export function obstructionFor(t,row){
  const plans=hardFibers[t];
  if(!plans)return null;
  const plan=(Array.isArray(plans)?plans:[plans]).find(p=>p.squarefree.join(',')===row.ds.join(','));
  if(!plan)return null;
  if(plan.ord)row={X:plan.ord.map(i=>row.X[i]),ds:plan.ord.map(i=>row.ds[i]),D:[row.D[plan.field]]};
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