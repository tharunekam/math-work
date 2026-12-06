"use strict";

function check(condition, label) {
  if (!condition) throw Error(label);
}

function parity(x) {
  x ^= x >>> 16; x ^= x >>> 8; x ^= x >>> 4;
  return (0x6996 >>> (x & 15)) & 1;
}

function pop(x) {
  let n = 0;
  while (x) { n++; x &= x - 1; }
  return n;
}

function bit(x,i) { return (x >>> i) & 1; }

function cube3() {
  const edges=[], faces=[], id=Array.from({length:8},()=>[]);
  for(let x=0;x<8;x++) for(let i=0;i<3;i++) if(!bit(x,i)) {
    id[x][i]=id[x^(1<<i)][i]=edges.length; edges.push([x,i]);
  }
  for(let i=0;i<3;i++) for(let j=0;j<i;j++) for(let x=0;x<8;x++)
    if(!(x&((1<<i)|(1<<j)))) faces.push({x,i,j,es:[id[x][i],id[x^(1<<j)][i],id[x][j],id[x^(1<<i)][j]]});
  function sizes(a) {return faces.map(({es})=>es.reduce((sum,e)=>sum+bit(a,e),0));}
  const perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]], maps=[];
  for(const p of perms) for(let t=0;t<8;t++) {
    const transform=x=>p.reduce((z,u,i)=>z^(bit(x,i)<<u),t);
    maps.push(edges.map(([x,i])=>id[transform(x)][p[i]]));
  }
  let squareFree=0, completions=0, completionFaces=0, oddTranslations=0, positiveHalf=0, isometricThree=0, cyclicThree=0;
  const examples=[];
  for(let mask=0;mask<4096;mask++) {
    const z=sizes(mask);
    if(z.includes(4)) continue;
    squareFree++;
    const images=maps.map(map=>{
      let image=0; for(let k=0;k<12;k++) image|=bit(mask,k)<<map[k];
      return sizes(image);
    });
    const defect=z.reduce((sum,a)=>sum+(a-2)**2,0);
    for(let a=0;a<8;a++) for(let b=a;b<8;b++) for(let c=b;c<8;c++) {
      const total=z.reduce((sum,_,k)=>sum+(images[a][k]+images[b][k]+images[c][k]-6)**2,0);
      check(total>=defect,"odd translation norm"); oddTranslations++;
    }
    for(let X=0;X<8;X++) {
      if(faces.some(({i,j},k)=>!z[k] && bit(X,i)===bit(X,j)))continue;
      for(let phase=0;phase<2;phase++) {
        let B=0,C=0;
        for(let e=0;e<12;e++){
          const [x,i]=edges[e], P=parity(x)^phase, residual=1+P-bit(mask,e);
          const first=P^bit(X,i);
          const b=+(first?0<residual:0>=2-residual), c=+(first?1<residual:1>=2-residual);
          check(b+c+bit(mask,e)===1+P,"residual load"); B|=b<<e; C|=c<<e;
        }
        for(const f of sizes(B).concat(sizes(C))) {check(1<=f&&f<=3,"completion face");completionFaces++;}
        completions++;
      }
    }
    if(pop(mask)!==6 || !z.includes(0)) continue;
    positiveHalf++;
    const labels=new Set(images.map(a=>a.join()));
    let has=false, cyclic=false;
    for(let a=0;a<48;a++){
      const wanted=z.map((v,k)=>6-v-images[a][k]);
      if(labels.has(wanted.join())) has=true;
      const m=maps[a], square=m.map(i=>m[i]);
      if(!square.every((i,k)=>m[i]===k))continue;
      const b=maps.findIndex(p=>p.every((v,k)=>v===square[k]));
      if(images[b].every((v,k)=>v===wanted[k])) {
        cyclic=true;
        if(examples.length<3&&!examples.some(v=>v.mask===mask))examples.push({mask,first:a,second:b});
      }
    }
    isometricThree+=+has; cyclicThree+=+cyclic;
  }
  check(squareFree===2902 && positiveHalf===132 && isometricThree===72,"Q3 census");
  return {squareFree,oddTranslations,completions,completionFaces,positiveHalf,isometricThree,cyclicThree,examples};
}

function rotateTripleBits(x,n) {
  let result=x;
  for(let i=0;i<n;i+=3){
    const v=(x>>>i)&7, w=((v<<1)&7)|(v>>>2);
    result=(result&~(7<<i))|(w<<i);
  }
  return result;
}

function stack(d,nx,h,b) {
  const sr=3*h, n=d+sr+b,N=1<<n,mainMask=(1<<d)-1,rotMask=(1<<sr)-1,xMask=(1<<nx)-1;
  function rotate(x) {return rotateTripleBits(x&mainMask,d)|(rotateTripleBits((x>>>d)&rotMask,sr)<<d)|((x>>>(d+sr))<<(d+sr));}
  const rotateI=i=>i<d+sr ? i-i%3+(i+1)%3 : i;
  const rotX=Array.from({length:1<<d},(_,x)=>[x,rotateTripleBits(x,d),rotateTripleBits(rotateTripleBits(x,d),d)]);
  const words=[[],[]];for(let t=0;t<1<<b;t++)words[parity(t)].push(t);
  const layers=Array.from({length:1<<(sr+b)},(_,s)=>{
    const r=s&rotMask, u=rotateTripleBits(r,sr), v=rotateTripleBits(u,sr), fixed=s>>>sr;
    const least=Math.min(r,u,v), j=r===least?0:v===least?1:2;
    const bucket=words[parity(fixed)], index=bucket.indexOf(fixed);
    const active=r!==u && index<3*Math.floor(bucket.length/3);
    return {active,j,role:(j+index%3)%3};
  });
  const rows=Array.from({length:2},()=>Array.from({length:3},()=>new Uint32Array(1<<d)));
  for(let x=0;x<1<<d;x++) {
    const xv=x&xMask,yv=x&~xMask;
    let Q=0, seen=0;const U=[];
    for(let i=0;i<nx;i+=2) {
      const u=bit(x,i)^bit(x,i+1);Q^=(seen&u)^bit(x,i+1); seen^=u; U.push(u);
    }
    for(let i=0;i<d;i++){
      const H=i<nx ? seen^U[i>>1]^(i&1) : Q^parity(yv&~(1<<i));
      for(let phase=0;phase<2;phase++){
        const P=1^parity(x&~(1<<i))^phase, r=1+P-H, first=P^+(i<nx);
        const B=+(first?0<r:0>=2-r),C=+(first?1<r:1>=2-r);
        rows[phase][0][x]|=H<<i;rows[phase][1][x]|=B<<i;rows[phase][2][x]|=C<<i;
      }
    }
  }
  const src=new Uint32Array(N), counts=Array(n).fill(0), histogram=Array(5).fill(0);
  let mainEmpty=0, middleSquares=0, physicalEdges=0, activeLayers=0, seedLayers=0;
  for(const l of layers){activeLayers+=+l.active;seedLayers+=+(l.active&&l.role===0);}
  for(let x=0;x<N;x++){
    const m=x&mainMask,s=x>>>d,phase=parity(s),{active,j,role}=layers[s];
    const t=(3-j)%3;
    for(let i=0;i<n;i++) {
      let f;
      if(i>=d) f=1^parity(x&~(1<<i));
      else if(active){
        const k=i-i%3+(i+t)%3;
        f=bit(rows[phase][role][rotX[m][t]],k);
      }else f=1^parity(m&~(1<<i))^phase^+(i%3===2);
      src[x]|=f<<i; if(!bit(x,i))counts[i]+=f;
    }
  }
  for(const count of counts)check(count===N/4,"source direction balance");
  const loads=Array.from({length:n},()=>new Uint8Array(N));
  for(let x=0;x<N;x++)for(let i=0;i<n;i++) {
    const u=rotate(x), v=rotate(u), a=rotateI(i),b=rotateI(a);
    const c=bit(src[x],i)+bit(src[u],a)+bit(src[v],b);
    const P=1^parity(x&~(1<<i));
    check(c===(i<d?1+P:3*P),"actual cyclic load");
    check(bit(src[x],i)===bit(src[x^(1<<i)],i),"edge symmetry");
    loads[i][x]=c;physicalEdges+=1-bit(x,i);
  }
  for(let x=0;x<N;x++) for(let i=0;i<n;i++) if(!bit(x,i)) for(let j=0;j<i;j++) if(!bit(x,j)) {
    const u=x^(1<<i),v=x^(1<<j);
    const f=bit(src[x],i)+bit(src[v],i)+bit(src[x],j)+bit(src[u],j);
    histogram[f]++;if(i<d&&j<d&&!f)mainEmpty++;
    check(loads[i][x]+loads[i][v]+loads[j][x]+loads[j][u]===6,"actual middle square");
    middleSquares++;
  }
  const seedEmpty=nx*(d-nx)*(1<<(d-4));
  check(histogram[4]===0&&mainEmpty===histogram[0]&&mainEmpty===seedLayers*seedEmpty&&mainEmpty>0,"source vacancy");
  return {dimension:n,main:d,X:nx,activeLayers,seedLayers,physicalEdges,middleSquares,sourceHistogram:histogram,edgesPerDirection:counts[0]};
}


function saturatedReadback() {
  let state=904177;
  const randomBit=()=>{state=(Math.imul(1664525,state)+1013904223)>>>0;return state>>>31;};
  const par=x=>x.reduce((a,b)=>a^b,0);
  function guard(x,i) {
    const a=2*((1+(i>>1))%3);
    return x[a]^x[a+1]^(i&1);
  }
  let guardEdges=0,guardMinorities=0;
  for(let m=0;m<64;m++) {
    const x=Array.from({length:6},(_,i)=>bit(m,i));
    for(let i=0;i<6;i++) {
      const orig=guard(x,i);
      const next=2*((1+(i>>1))%3);
      const y=x.slice(); y[i]^=1;
      check([next,next+1].some(j=>{
        const z=x.slice();z[j]^=1;
        return guard(x,j)!==orig && guard(y,j)!==orig && guard(z,i)!==orig;
      }),"guard minority edge");
      guardMinorities++;guardEdges+=1-x[i];
    }
  }
  function base24(x) {
    const groups=Array.from({length:4},(_,k)=>x.slice(k*6,k*6+6)), q=groups.map(par);
    return groups.flatMap((g,k)=>g.map((_,i)=>{
      let phase=q[k^1];
      phase^= k<2 ? q[2+(1-k)] : q[k-2];
      return guard(g,i)^phase;
    }));
  }
  function bulk(x,nxBulk) {
    const g=x.slice(0,6), u=x.slice(6,6+nxBulk), nx=6+nxBulk;
    const A=x.slice(nx,nx+6), T=x.slice(nx+6,nx+12), V=x.slice(nx+12);
    const xPart=g.concat(u), pg=par(g),pu=par(u),pa=par(A),pt=par(T),pv=par(V),px=pg^pu;
    let Q=0,seen=0;
    const pairs=[];
    for(let i=0;i<nx;i+=2){const v=xPart[i]^xPart[i+1];Q^=(v&seen)^xPart[i+1];pairs.push(v);seen^=v;}
    return g.map((_,i)=>guard(g,i)^pv^pt)
      .concat(u.map((_,i)=>seen^pairs[(i+6)>>1]^(i&1)^pa),
        A.map((_,i)=>guard(A,i)^pg^pv^pt),
        T.map((_,i)=>guard(T,i)^pu),
        V.map(v=>Q^(pa&px)^pv^v^pt));
  }
  function complete(x,v,nx,role,phase) {
    if(role===0)return v;
    const p=1^par(x)^phase;
    return v.map((b,i)=>((i<nx)===(role===1))?1^b:p^x[i]);
  }
  function rot(x){
    const out=[];
    for(let j=0;j<x.length;j+=72)out.push(...x.slice(j+48,j+72),...x.slice(j,j+48));
    return out;
  }
  function bank(x) {
    const n=x.length, p=par(x), out=[];
    for(let j=0;j<n;j+=24){
      const block=x.slice(j,j+24),role=(j/24)%3,foreign=p^par(block);
      out.push(...complete(block,base24(block),12,role,0).map(b=>b^foreign));
    }
    return out;
  }
  const nMain=72,nSelector=72,nxBulk=26,nx=nxBulk+6;
  function stackRows(x) {
    const a=x.slice(0,nMain), s=x.slice(nMain),phase=par(s);
    const t=rot(s),u=rot(t), s0=s.join(""),s1=t.join(""),s2=u.join("");
    let main;
    if(s0===s1)main=bank(a).map(v=>v^phase);
    else{
      const least=[s0,s1,s2].sort()[0],j=s0===least?0:s2===least?1:2;
      const m=j===0?a:j===1?rot(rot(a)):rot(a);
      const mRow=complete(m,bulk(m,nxBulk),nx,j,phase);
      main=j===0?mRow:j===1?rot(mRow):rot(rot(mRow));
    }
    return main.concat(bank(s).map(v=>v^par(a)));
  }
  function rotateStack(x){return rot(x.slice(0,nMain)).concat(rot(x.slice(nMain)));}
  function audit(name,n,pattern,draw,relabel,roots,requireCovered,requireBiSat,goal) {
    let testedEdges=0,squares=0,omissions=0,present=0,empty=0,loadTests=0;
    for(let k=0;k<roots;k++){
      const x=draw(k), row=pattern(x),near=[];
      for(let i=0;i<n;i++){
        const y=x.slice();y[i]^=1;const ry=pattern(y);check(ry[i]===row[i],name+" symmetric"); near.push(ry); testedEdges++;
      }
      for(let i=0;i<n;i++) {
        let found=false;
        for(let j=0;j<n;j++)if(j!==i){
          const t=row[j]+near[j][i]+near[i][j];
          if(!row[i]&&t===3||row[i]&&t===0)found=true;
          if(j<i){const v=t+row[i];check(v!==4&&(!requireCovered||v>0),name+" allowed face");squares++;empty+=+(v===0);}
        }
        if(!row[i]){check(found,name+" omitted detour");omissions++;}
        if(row[i]&&requireBiSat){check(found,name+" retained minority");present++;}
      }
      if(relabel){
        const rx=relabel(x),rrx=relabel(rx),p=relabel,recover=bits=>p(p(bits));
        const sum1=recover(pattern(rx)),sum2=p(pattern(rrx));
        for(let i=0;i<n;i++){
          check(row[i]+sum1[i]+sum2[i]===goal(x,i),name+" isometric load");
          loadTests++;
        }
      }
    }
    return {name,roots,testedEdges,squares,omissions,present,empty,loadTests};
  }
  const draw=n=>()=>Array.from({length:n},randomBit);
  const results=[];
  for(const [n,nx,base] of [[22,8,x=>bulk(x,2)],[24,12,base24]]){
    for(let role=0;role<3;role++) {
      const use=x=>complete(x,base(x),nx,role,0);
      results.push(audit("Q"+n+" role "+role,n,use,draw(n),null,768,n===24||role!==0,n===24||role!==0));
    }
  }
  const countGoal=(x,i)=>1+(1^par(x)^x[i]);
  results.push(audit("Q72 selector bank",72,bank,draw(72),rot,384,true,true,countGoal));
  const fullDraw=k=>{
    const a=draw(72)();
    if(k%4===0){const w=draw(24)();return a.concat(w,w,w);}
    return a.concat(draw(72)());
  };
  results.push(audit("Q144 saturated cyclic stack",144,stackRows,fullDraw,rotateStack,256,false,false,countGoal));
  let fixedRoots=0, mixed=0,mainFaces=0,selectorFaces=0;
  for(let k=0;k<24;k++){
    const x=fullDraw(k);
    const s=x.slice(nMain); fixedRoots+=+(rot(s).join("")===s.join(""));
    const roots=[x,rotateStack(x),rotateStack(rotateStack(x))];
    const atRoot=roots.map(stackRows);
    const near=Array.from({length:nMain+nSelector},(_,i)=>{
      let e=Array(nMain+nSelector).fill(0);e[i]=1;
      const dirs=[e.indexOf(1),rotateStack(e).indexOf(1),rotateStack(rotateStack(e)).indexOf(1)];
      return roots.map((r,h)=>{const z=r.slice();z[dirs[h]]^=1;return stackRows(z);});
    });
    const dirs=Array.from({length:144},(_,i)=>[i,(i-i%72)+((i%72+24)%72),(i-i%72)+((i%72+48)%72)]);
    for(let i=0;i<144;i++)for(let j=0;j<i;j++){
      let faceSum=0;
      for(let h=0;h<3;h++){
        const a=dirs[i][h],b=dirs[j][h];
        faceSum+=atRoot[h][a]+atRoot[h][b]+near[i][h][b]+near[j][h][a];
      }
      check(faceSum===6,"three actual Q144 faces");
      if(i<nMain)mainFaces++;else if(j>=nMain)selectorFaces++;else mixed++;
    }
  }
  return {guardEdges,guardMinorities,rootedTests:results,Q144Direct:{fixedRoots,mainFaces,selectorFaces,mixed}};
}


function oddGramChecks(){
  let signedRestrictions=0, affineThinnings=0;
  const idx=Array.from({length:8},()=>[]);let E=0;
  for(let x=0;x<8;x++)for(let i=0;i<3;i++)if(!bit(x,i))idx[x][i]=idx[x^(1<<i)][i]=E++;
  for(let mask=0;mask<4096;mask++){
    const sig=(x,i)=>2*bit(mask,idx[x][i])-1;
    for(let dirs=1;dirs<8;dirs++){
      const m=pop(dirs);if(m<2)continue;
      for(let root=0;root<8;root++){
        if(root&dirs)continue;
        let numerator=0,adj=0,fc=0;
        for(let i=0;i<3;i++)if(bit(dirs,i)){
          let h=0;
          for(let u=0;u<8;u++)if(!(u&~dirs)&&!bit(u,i))
            h+=(parity(u)?-1:1)*sig(root^u,i);
          numerator+=Math.abs(h);
          for(let j=0;j<i;j++)if(bit(dirs,j))
            for(let u=0;u<8;u++)if(!(u&~dirs)&&!bit(u,i)&&!bit(u,j)){
              const x=root^u;
              adj+=+(sig(x,i)!==sig(x^(1<<j),i)&&sig(x,j)!==sig(x^(1<<i),j));fc++;
            }
        }
        check(numerator**2*fc<=(1<<(2*(m-1)))*(m*fc+m*(m-1)*adj),"signed absolute Gram");
        signedRestrictions++;
      }
    }
  }
  const d=5,N=1<<d;
  for(let code=0;code<3**(d+1);code++){
    let rem=code, w=[];for(let i=0;i<=d;i++){w.push(rem%3-1);rem=Math.floor(rem/3);}
    const norms=new Int32Array(N);
    for(let mask=0;mask<N;mask++)for(let x=0;x<N;x++){
      let z=w[0];
      for(let i=0;i<d;i++)if(bit(mask,i))z+=bit(x,i)?-w[i+1]:w[i+1];
      norms[mask]+=Math.abs(z);
    }
    for(let k=0;k<=d;k++){
      let subtotal=0,size=0;
      for(let mask=0;mask<N;mask++)if(pop(mask)===k){subtotal+=norms[mask];size++;}
      check(d*subtotal>=k*size*norms[N-1],"signed affine thinning");affineThinnings++;
    }
  }
  return {signedRestrictions,affineThinnings};
}


function simultaneous(d,nx){
  const n=d+5,N=1<<n,mm=(1<<d)-1,src=new Uint32Array(N);
  const seeds=Array.from({length:1<<d},(_,x)=>{
    let Q=0,total=0,R=0;const u=[];
    for(let i=0;i<nx;i+=2){const v=bit(x,i)^bit(x,i+1);u.push(v);Q^=(total&v)^bit(x,i+1);total^=v;}
    for(let i=0;i<d;i++){
      const row=i<nx ? total^u[i>>1]^(i&1) : Q^parity((x>>nx)&~(1<<(i-nx)));
      R|=row<<i;
    }return R;
  });
  const rot=x=>rotateTripleBits(x&mm,d)|(rotateTripleBits((x>>d)&7,3)<<d)|((x>>(d+3))<<(d+3));
  const rd=i=>i>=d+3?i:i-i%3+(i+1)%3;
  const counts=Array(n).fill(0);
  for(let x=0;x<N;x++){
    const m=x&mm,r=(x>>d)&7,t=x>>(d+3),v=rotateTripleBits(r,3),w=rotateTripleBits(v,3);
    const least=Math.min(r,v,w),j=least===r?0:least===w?1:2, inv=(3-j)%3, old=inv===0?m:inv===1?rotateTripleBits(m,d):rotateTripleBits(rotateTripleBits(m,d),d);
    for(let i=0;i<n;i++){
      let val;
      const P=1^parity(x&~(1<<i));
      if(i>=d)val=P;
      else if(r===v)val=P^+(i%3===2);
      else{
        const ix=i-i%3+(i+inv)%3,colB=1+((1-j+3)%3),colC=1+((2-j+3)%3);
        const phase=1^parity(old&~(1<<ix))^parity(r);
        const S=phase^parity(ix<nx?colC:colB);
        const role=t===0?3:(t-1+j)%3, H=bit(seeds[old],ix);
        if(role===0)val=H;
        else if(role===3)val=1^S;
        else val=(ix<nx)===(role===1)?1^H:S;
      }
      src[x]|=val<<i;if(!bit(x,i))counts[i]+=val;
    }
  }
  for(const x of counts)check(x===N/4,"simultaneous direction balance");
  const loads=Array.from({length:n},()=>new Uint8Array(N)),hist=[0,0,0,0,0];let faces=0,physical=0;
  for(let x=0;x<N;x++)for(let i=0;i<n;i++){
    const cap=bit(src[x],i)+bit(src[rot(x)],rd(i))+bit(src[rot(rot(x))],rd(rd(i)));
    const four=[0,1,2,3].reduce((s,t)=>s+bit(src[x^(t<<(d+3))],i),0);
    check(four===2,"four physical translates");check(bit(src[x],i)===bit(src[x^(1<<i)],i),"simultaneous symmetric");
    check(cap===(i<d?1+(1^parity(x&~(1<<i))):3*(1^parity(x&~(1<<i)))),"three physical isometries");
    loads[i][x]=cap;physical+=1-bit(x,i);
  }
  for(let x=0;x<N;x++)for(let i=0;i<n;i++)if(!bit(x,i))for(let j=0;j<i;j++)if(!bit(x,j)){
    const a=x^(1<<i),b=x^(1<<j);
    hist[bit(src[x],i)+bit(src[b],i)+bit(src[x],j)+bit(src[a],j)]++;
    check(loads[i][x]+loads[i][b]+loads[j][x]+loads[j][a]===6,"joint three-copy face");faces++;
  }
  check(hist[4]===0&&hist[0]===6*nx*(d-nx)*(1<<(d-4)),"joint vacancy");
  return {dimension:n,physical,faces,sourceHistogram:hist,edgesPerDirection:counts[0]};
}

console.log(JSON.stringify({q3:cube3(),simultaneous:[simultaneous(6,4),simultaneous(9,4),simultaneous(12,6)],oddGram:oddGramChecks(),saturated:saturatedReadback(),actualStacks:[stack(6,4,1,3),stack(9,4,1,3),stack(12,6,1,3)]},null,2));
