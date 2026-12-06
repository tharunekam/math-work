'use strict';

function check(ok,message){if(!ok)throw Error(message);}
function pop(x){let n=0;for(;x;x&=x-1)n++;return n;}
function parity(x){return pop(x)&1;}
function phase(mask,x){return parity(mask&x)?-1:1;}
function permutations(a){
  if(!a.length)return [[]];
  return a.flatMap((v,i)=>permutations(a.slice(0,i).concat(a.slice(i+1))).map(p=>[v,...p]));
}

// Four-dimensional Hadamard columns, and their two-dimensional versions,
// implement exact basic rounding on the dyadic blocks in this small model.
function columns(block,repeat){
  const d=block.length;
  const rows=[];
  for(let k=0;k<d;k++)for(let j=0;j<repeat;j++){
    const v=Array(4).fill(0);
    block.forEach((i,b)=>{v[i]=phase(k,b);});
    const a=v.reduce((s,u,i)=>s+(u===-1?1<<i:0),0);
    const b=v.reduce((s,u,i)=>s+(u===1?1<<i:0),0);
    rows.push({v,a,b,k});
  }
  return rows;
}
const root=columns([0,1,2,3],16);
const halves=[columns([0,1],2),columns([2,3],2)];
const leaves=Array.from({length:4},(_,i)=>columns([i],3));
const groups=[...root,...halves.flat(),...leaves.flat()];
const q=4*groups.length;

function roundBlock(residual,axes,cols,repeat){
  const d=axes.length,trits=[];
  for(let k=0;k<d;k++){
    const r=axes.reduce((s,i,b)=>s+residual[i]*phase(k,b),0)/d;
    const t=Math.round(r);
    if(Math.abs(t)>repeat)return null;
    for(let j=0;j<repeat;j++)trits.push(j<Math.abs(t)?Math.sign(t):0);
  }
  for(let h=0;h<cols.length;h++)for(const i of axes)residual[i]-=trits[h]*cols[h].v[i];
  check(axes.reduce((s,i)=>s+residual[i]**2,0)<=d*d,'rounded block radius');
  return trits;
}

function fitAtStar(r){
  const residual=[...r];
  const rt=roundBlock(residual,[0,1,2,3],root,16);
  if(!rt)return null;
  const ht=[];
  for(let j=0;j<2;j++){
    const block=[2*j,2*j+1],t=roundBlock(residual,block,halves[j],2);
    check(t!==null,'half-block capacity');ht.push(...t);
  }
  const lt=[];
  for(let i=0;i<4;i++){
    check(Math.abs(residual[i])<=3,'leaf capacity');
    for(let k=0;k<3;k++)lt.push(k<Math.abs(residual[i])?Math.sign(residual[i]):0);
  }
  const T=[...rt,...ht,...lt];
  for(let i=0;i<4;i++)check(groups.reduce((s,G,j)=>s+G.v[i]*T[j],0)===r[i],'integer star');
  return T;
}

function actualCube() {
  const n=4,V=1<<n,axes=[0,1,2,3];
  const edges=[],index=Array.from({length:V},()=>[]),stars=[];
  for(let y=0;y<V;y++)if(parity(y)){
    const star=[];
    for(const i of axes){
      const x=y^(1<<i),e=edges.length;
      edges.push({y,x,i,sigma:phase((1<<i)-1,x)});
      index[x][i]=e;index[y][i]=e;star.push(e);
    }
    stars.push(star);
  }
  const g=[];
  for(const perm of permutations(axes))for(let shift=0;shift<V;shift++){
    const move=x=>perm.reduce((v,k,i)=>v^(((x>>i)&1)<<k),shift);
    g.push(edges.map(e=>index[move(e.x)][perm[e.i]]));
  }
  const faces=[];
  for(let x=0;x<V;x++)for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)
    if(!(x&((1<<i)|(1<<j))))faces.push([index[x][i],index[x^(1<<j)][i],index[x][j],index[x^(1<<i)][j]]);
  let state=98413;
  function rand(k){state=(Math.imul(1664525,state)+1013904223)>>>0;return Math.floor(state/2**32*k);}
  let sources=0,ensembles=0,oddChildren=0,physicalLoads=0,childFaces=0,positiveInputs=0,fullInputs=0;
  const maxL1=[];
  for(let trial=0;trial<70;trial++){
    const order=edges.map((_,i)=>i);
    for(let i=order.length-1;i>0;i--){const j=rand(i+1);[order[i],order[j]]=[order[j],order[i]];}
    const H=Array(32).fill(0);order.slice(0,16).forEach(e=>{H[e]=1;});
    if(trial===0)edges.forEach((e,i)=>{H[i]=Number(e.i<2);});
    if(trial===1)edges.forEach((e,i)=>{H[i]=parity(e.x&~(1<<e.i));});
    sources++;
    if(faces.some(f=>f.every(e=>H[e]===0)))positiveInputs++;
    if(faces.some(f=>f.every(e=>H[e]===1)))fullInputs++;
    let accepted=false;
    for(let attempt=0;attempt<30&&!accepted;attempt++){
      const C=Array(32).fill(0);
      for(let k=0;k<q/2;k++){const map=g[rand(g.length)];H.forEach((v,e)=>{C[map[e]]+=2*v;});}
      const T=stars.map(star=>fitAtStar(star.map(e=>(2*C[e]-q)*edges[e].sigma/4)));
      if(T.some(x=>x===null))continue;
      const children=Array.from({length:q},()=>Array(32).fill(0));
      stars.forEach((star,s)=>{
        groups.forEach((G,j)=>{
          const t=T[s][j], signs=t===0?[1,-1]:[t,t];
          star.forEach(e=>{
            const {sigma,x,y}=edges[e];
            signs.forEach((value,h)=>{
              const offset=4*j+2*h;
              const b1=value*phase(G.a,y),b2=-value*phase(G.b,y);
              children[offset][e]=Number(sigma*phase(G.a,x)*b1===1);
              children[offset+1][e]=Number(sigma*phase(G.b,x)*b2===1);
            });
          });
        });
      });
      children.forEach(K=>{
        for(const f of faces){const v=f.reduce((s,e)=>s+K[e],0);check(v===1||v===3,'odd child face');childFaces++;}
        oddChildren++;
      });
      C.forEach((v,e)=>{check(v===children.reduce((s,K)=>s+K[e],0),'exact original load');physicalLoads++;});
      maxL1.push(Math.max(...stars.map(star=>star.reduce((s,e)=>s+Math.abs(2*C[e]-q)/4,0))));
      accepted=true;ensembles++;
    }
    check(accepted,'no compatible sampled ensemble');
  }
  return {dimension:n,copies:q,sources,ensembles,positiveInputs,fullInputs,oddChildren,physicalLoads,childFaces,maximumSignedStarL1AfterDivision:Math.max(...maxL1)};
}

function localGrid(){
  let demands=0,starReconstructions=0;
  for(let a=-4;a<=4;a++)for(let b=-4;b<=4;b++)for(let c=-4;c<=4;c++)for(let d=-4;d<=4;d++){
    const t=fitAtStar([a,b,c,d]);check(t!==null,'grid target capacity');
    demands++;starReconstructions+=4;
  }
  return {dimension:4,demands,starReconstructions};
}

function parityAbsorption() {
  const n=3,V=8,edge=(x,i)=>4*i+(x%(1<<i))+Math.floor(x/(1<<(i+1)))*(1<<i);
  const F=[],axis=[],rowPhase=[];
  let odd=0;
  for(let x=0;x<V;x++)for(let i=0;i<n;i++)if(!((x>>i)&1)){
    const e=edge(x,i);axis[e]=i;rowPhase[e]=parity(x&~(1<<i));
    if(phase((1<<i)-1,x)===1)odd|=1<<e;
    for(let j=i+1;j<n;j++)if(!((x>>j)&1))F.push([e,edge(x^(1<<j),i),edge(x,j),edge(x^(1<<i),j)]);
  }
  const bit=(G,e)=>(G>>e)&1,par=(G,f)=>f.reduce((s,e)=>s^bit(G,e),0);
  let arbitrary=0,compatible=0,coveredSlots=0,oddSlots=0,edgeLoads=0;
  for(let P=0;P<4096;P++)for(let q=12;q<16;q++){
    if(F.every(f=>par(P,f)===(q%2))){
      const slots=q%2?[P]:[odd,odd^P];
      if((q-slots.length)%4)slots.push(odd,odd);
      check((q-slots.length)%4===0,'odd residual slots');
      slots.forEach(G=>{check(F.every(f=>par(G,f)===1),'all peeled slots odd');oddSlots++;});
      for(let e=0;e<12;e++)check(slots.reduce((s,G)=>s^bit(G,e),0)===bit(P,e),'peeled edge parity');
      compatible++;
    }
    const s=(q-2*n)%4,slots=Array(s).fill(odd);
    for(let i=0;i<n;i++){
      let A=0,B=0;
      for(let e=0;e<12;e++){
        if(axis[e]===i){
          const needed=bit(P,e)^((s%2)*bit(odd,e))^((n-1)%2);
          A|=needed<<e;
        }else{A|=rowPhase[e]<<e;B|=(1-rowPhase[e])<<e;}
      }
      slots.push(A,B);
    }
    slots.forEach(G=>{check(F.every(f=>{const k=f.reduce((t,e)=>t+bit(G,e),0);return k>0&&k<4;}),'flexible parity absorbers');coveredSlots++;});
    for(let e=0;e<12;e++){check(slots.reduce((t,G)=>t^bit(G,e),0)===bit(P,e),'arbitrary physical residual');edgeLoads++;}
    check((q-slots.length)%4===0,'arbitrary residual slots');arbitrary++;
  }
  return {arbitrary,compatible,coveredSlots,oddSlots,edgeLoads};
}

function editEntropy() {
  const binom=(n,k)=>{let b=1;for(let j=1;j<=k;++j)b=b*(n-j+1)/j;return b;};
  let volumeTests=0,exactExceptions=0,matchingTuples=0;
  for(let d=1;d<=6;++d) for(let B=0;B<=9;++B) {
    const dp=Array(B+1).fill(0);dp[0]=1;
    let dist=dp;
    for(let j=0;j<d;++j) {
      const next=Array(B+1).fill(0);
      for(let s=0;s<=B;++s) for(let a=-B+s;a<=B-s;++a) next[s+Math.abs(a)]+=dist[s];
      dist=next;
    }
    check(dist.reduce((a,b)=>a+b,0)<=2**d*binom(d+B,d),'integer l1 volume bound');++volumeTests;
  }
  // Q2: count each physical residual once even if different slots realize it.
  const odd=Array.from({length:16},(_,i)=>i).filter(i=>pop(i)%2===1);
  for(let q=2;q<=8;q+=2) for(let k=0;k<=q;k+=2) {
    const mid=(q-k)/2;
    for(let code=0;code<(k+1)**4;++code) {
      let word=code;const demand=[];
      for(let e=0;e<4;++e){demand.push(mid+word%(k+1));word=Math.floor(word/(k+1));}
      const slots=[];
      for(let j=0;j<mid;++j) slots.push(1,14);
      for(let j=0;j<k;++j) slots.push(demand.reduce((s,v,e)=>s|((j<v-mid?1:0)<<e),0));
      check(slots.every((g,i)=>i>=q-k||odd.includes(g)),'ordinary exceptional slot prefix');
      for(let e=0;e<4;++e)check(slots.reduce((s,g)=>s+((g>>e)&1),0)===demand[e],'unrestricted exceptional integer load');
      ++exactExceptions;
    }
  }
  // Matchings in Q2, with axes alternating on the cycle.
  const match=[0,1,2,4,8,5,10];
  for(const g of odd) for(const plus of match) for(const minus of match) {
    const h=(g|plus)&(~minus)&15;
    check(pop(h^g)<=pop(plus)+pop(minus),'matching edit charge');++matchingTuples;
  }
  return {volumeTests,exactExceptions,matchingTuples};
}

console.log(JSON.stringify({format:'integer-odd-star-realization-v1',localGrid:localGrid(),cube:actualCube(),parityAbsorption:parityAbsorption(),editEntropy:editEntropy()},null,2));
