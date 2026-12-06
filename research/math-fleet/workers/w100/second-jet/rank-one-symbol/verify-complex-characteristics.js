"use strict";

function verifyComplexCharacteristics() {
  let identities=0;
  // Gaussian Laurent polynomials in t,Q,R,b,A. All coefficients in these
  // expansions are integers or half-integers of magnitude less than 1024.
  const dim=5, zero=()=>new Map(), unit=Array(dim).fill(0);
  function term(re,im=0,ex=unit){return re===0&&im===0?zero():new Map([[ex.join(','),[re,im]]]);}
  function add(...polynomials) {
    const total = zero();
    for (const polynomial of polynomials) {
      for (const [key, [real, imag]] of polynomial) {
        const [priorReal, priorImag] = total.get(key) || [0, 0];
        const sum = [priorReal + real, priorImag + imag];
        if (sum[0] || sum[1]) total.set(key, sum);
        else total.delete(key);
      }
    }
    return total;
  }
  function mul2(left, right) {
    let total = zero();
    for (const [leftKey, [a, b]] of left) {
      const leftPowers = leftKey.split(',').map(Number);
      for (const [rightKey, [c, d]] of right) {
        const rightPowers = rightKey.split(',').map(Number);
        const powers = leftPowers.map((exponent, i) => exponent + rightPowers[i]);
        total = add(total, term(a*c-b*d, a*d+b*c, powers));
      }
    }
    return total;
  }
  function mul(...ps){return ps.reduce(mul2,term(1));}
  const neg=p=>mul(term(-1),p), sub=(p,q)=>add(p,neg(q)), sq=p=>mul(p,p);
  function variable(i,n=1){let ex=unit.slice();ex[i]=n;return term(1,0,ex);}
  function eq(p,q,label){if(sub(p,q).size)throw Error(label);identities++;}
  const t=variable(0), inv=variable(0,-1), Q=variable(1), R=variable(2), b=variable(3), A=variable(4);
  const one=term(1),two=term(2),half=term(.5),I=term(0,1),z=zero();
  const P=mul(add(two,sq(inv)),R), T=mul(add(two,sq(t)),Q);
  const Ctab={'000':P,'001':Q,'011':R,'111':T,'002':mul(half,b),'112':mul(half,b),'222':A};
  const C=(x,y)=>[0,1,2].map(i=>add(...x.flatMap((u,j)=>y.map((v,k)=>mul(u,v,Ctab[[i,j,k].sort().join('')]||z)))));
  const dot=(x,y)=>add(...x.map((v,k)=>mul(v,y[k])));
  const alpha=[one,mul(I,t),z], H=[add(P,mul(I,t,Q)),sub(T,mul(I,inv,R)),b], n=[neg(mul(I,t)),one,z];
  const c=mul(two,sub(Q,mul(I,t,R))),s=mul(two,add(one,sq(t)),sub(Q,mul(I,inv,R)));
  const ar=add(P,R),ai=mul(t,add(Q,T));eq(dot(alpha,H),add(ar,mul(I,ai)),'a');
  for(let j=0;j<3;j++){let basis=[z,z,z];basis[j]=one;let out=C(alpha,basis);for(let k=0;k<3;k++)eq(mul(two,out[k]),add(mul(alpha[k],H[j]),mul(H[k],alpha[j])),'polar coefficients');}
  const cNN=C(n,n), complement=sub(one,sq(t));
  for(let j=0;j<3;j++)eq(cNN[j],j<2?mul(c,n[j]):mul(half,b,complement),'Cnn');
  eq(dot(n,H),s,'h(n)');
  const pos=mul(two,sub(one,sq(sq(t))),add(sq(Q),mul(sq(R),sq(inv))));
  eq(mul(s,sub(c,mul(half,s))),pos,'positive product');
  const hnn=dot(H,cNN), positive=add(pos,mul(half,sq(b),complement));
  eq(sub(hnn,mul(half,sq(s))),positive,'positive residual');
  const m=[...n.slice(0,2).map(v=>neg(mul(b,v))),s];
  eq(dot(m,H),z,'m.H');eq(dot(m,alpha),z,'m.alpha');
  eq(dot(C(H,m),n),neg(mul(b,positive)),'annihilator contradiction');
  const e3=[z,z,one];
  for(let j=0;j<3;j++)eq(C(e3,n)[j],mul(half,b,n[j]),'full mixed identity');
  eq(mul(two,sub(T,mul(term(2),Q))),mul(two,sq(t),Q),'spectrum interval');
  let resonances=[];
  for(let m=0;m<=3;m++)for(let n=0;n<=3-m;n++)if(m>n){let p=15+4*n,q=6*(m-n);for(let h=q;h>=2;h--)if(p%h===0&&q%h===0){p/=h;q/=h;}resonances.push(`${m}:${n}=${p}/${q}`);if(6*p<=0||7*p+35*q<=0)throw Error('factor weight');}
  if(resonances.join(',')!=='1:0=5/2,2:0=5/4,2:1=19/6,3:0=5/6')throw Error('resonances');
  // Ordinary quartic on tensor entries, independent of the binary identities.
  const prime=1009,mod=x=>(x%prime+prime)%prime;
  function pow(a,n){let r=1;for(;n;n=Math.floor(n/2),a=mod(a*a))if(n%2)r=mod(r*a);return r;}
  const rootI=Array.from({length:prime},(_,i)=>i).find(i=>i*i%prime===prime-1);
  function symKeys(dim,degree,min=0){if(!degree)return [[]];return Array.from({length:dim-min},(_,j)=>j+min).flatMap(j=>symKeys(dim,degree-1,j).map(rest=>[j,...rest]));}
  function rank(rows, width) {
    let next = 0;
    for (let col = 0; col < width && next < rows.length; col++) {
      let pivot = next;
      while (pivot < rows.length && !rows[pivot][col]) pivot++;
      if (pivot === rows.length) continue;
      [rows[next], rows[pivot]] = [rows[pivot], rows[next]];
      const inverse = pow(rows[next][col], prime-2);
      for (let j = col; j < width; j++) rows[next][j] = mod(rows[next][j] * inverse);
      for (let i = next+1; i < rows.length; i++) {
        const factor = rows[i][col];
        if (!factor) continue;
        for (let j = col; j < width; j++) rows[i][j] = mod(rows[i][j] - factor * rows[next][j]);
      }
      next++;
    }
    return next;
  }
  let seed=23605;const rand=()=>{seed=(48271*seed)%2147483647;return seed%prime;};
  function sample(dim,values,alpha) {
    const keys=symKeys(dim,3).map(k=>k.join('')),positions=new Map(keys.map((k,j)=>[k,j])),Cvals=keys.map(k=>values[k]||0),Dvals=keys.map((_,j)=>keys.map((__,k)=>Number(j===k)));
    const table=Array.from({length:dim},(_,i)=>Array.from({length:dim},(_,j)=>Array.from({length:dim},(_,k)=>positions.get([i,j,k].sort().join('')))));
    const contract=(C,u,v)=>table.map(m=>mod(m.reduce((s,a,j)=>s+u[j]*a.reduce((t,k,l)=>t+v[l]*C[k],0),0)));
    const dir=(u,v)=>mod(u.reduce((s,x,j)=>s+x*v[j],0));
    const directions=symKeys(dim,2),samples=[],proRows=[],symbolRows=[];
    for(let it=0;it<40;it++){const v=Array.from({length:dim},rand),F=contract(Cvals,v,v);
      // Each column corresponds to one cubic coordinate and derivative direction.
      const qcols=Dvals.flatMap(D=>{const G=contract(D,v,v),CG=contract(Cvals,v,G),DF=contract(D,v,F);return Array.from({length:dim},(_,j)=>CG.map((val,h)=>mod(2*v[j]*val+5*F[j]*G[h]-4*v[j]*DF[h])));});
      for(let h=0;h<dim;h++){
        const row=qcols.map(z=>z[h]);samples.push(row);
        symbolRows.push(Dvals.map((_,j)=>dir(alpha,row.slice(j*dim,(j+1)*dim))));
        // A second derivative is symmetric in its two derivative slots.
        for(let k=0;k<dim;k++)proRows.push(Dvals.flatMap((_,j)=>directions.map(([a,b])=>a===k?row[j*dim+b]:b===k?row[j*dim+a]:0)));
      }
    }
    return {unknowns:Dvals.length,symbol:rank(symbolRows,Dvals.length),first:[rank(samples,Dvals.length*dim),Dvals.length*dim],second:[rank(proRows,Dvals.length*directions.length),Dvals.length*directions.length]};
  }
  const controls=[['binary',2,{'001':4,'111':9},[1,mod(rootI*pow(2,prime-2))]],['xyz',3,{'012':1},[1,rootI,0]],['pure-trace',3,{'000':3,'011':1,'022':1},[1,mod(3*rootI),1]],['extra-radical',3,{'000':1,'111':1},[0,0,1]]].map(([label,d,T,a])=>({label,...sample(d,T,a)}));
  for(const c of controls.slice(0,3))if(c.symbol!==c.unknowns||c.second[0]!==c.second[1])throw Error(c.label);
  if(controls[3].symbol!==controls[3].unknowns-1)throw Error('radical');
  return {identities,resonances,prime,controls};
}

console.log(JSON.stringify(verifyComplexCharacteristics(),null,2));
