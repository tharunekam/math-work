"use strict";
// Exact finite tests of reservoir, overlap variance and trade identities. Not a proof of asymptotic LLT or connectivity.
function regression(){
  "use strict";
  const donors=[
    [336,486,2342,3092,3131,3678,4775,5136,7888,8700,10031,11045,12247,12405,13460,14718,15135,16130,17145,18935,20060,21376,21450,23638,26068,26342,26956,27136,27551,29268,29430],
    [7550,10764,10834,17052,17157,18645,18852,22279,23056,24143,24650,26901,30976,33353,33370,35533,36265,38820,41830,44400,47414,52638,54060,55063,56075,56806,56929,57575,59630,59679,60222,64043,68580,70309,70686,71274,71910,72565,72902,75009,75201,79049,79376],
    [3362,4426,14325,18167,22138,30700,30835,32058,34189,35027,38685,40265,44046,44677,47580,51029,57418,58043,60263,64038,69932,74550,76440,85528,86369,91266,94925,97613,99388,101762,102960,104552,106650,110705,114366,117225,124607,125633,129422,129883,139420,139858,147988,152857,159270,169417,171691,173552,183391,184129,187795,194029,194326,195683,198978,199289,202246,204233,208180,216151,216415],
    [5267,5618,11649,14905,17441,22222,39276,40678,41412,44176,50111,60477,62325,62686,63071,79846,84939,87401,98541,114797,115130,124737,125687,132157,132299,139683,157641,157809,164888,166493,166615,168101,172241,178811,186160,202984,214176,215982,216575,232859,241129,250951,262169,267955,285520,292035,305307,306462,308922,317801,320958,352467,355765,358625,371510,375090,384932,392555,399111,408758,410322,417141,419680,422866,424394,429072,440770,440921,459359,461933,462805,463632,465033,471575,472516,477666,478093,484445,485351]
  ];
  const st={rows:0,tripleSums:0,centralIntervalTests:0,centralIntervalsCovered:0,centralIntegerCells:0,reservoirQueries:0,reservoirSuccess:0,fibres:0,hWords:0,degreeChecks:0,overlapPairs:0,varianceChecks:0,fibrePathsAttempted:0,fibrePathsCompleted:0,fibreTradeChecks:0,crossScalePaths:0,crossScaleTradeChecks:0,latticePaths:0,latticeTradeChecks:0,partialSums:0,sprinklingChecks:0};
  let seed=410824;
  const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
  const check=(x,msg)=>{if(!x)throw Error(msg)};
  const sum=A=>A.reduce((s,a)=>s+a,0);
  const distinct=A=>new Set(A).size===A.length;
  const key=A=>A.slice().sort((a,b)=>a-b).join(",");
  const omit=(A,B)=>{const S=new Set(B);return A.filter(a=>!S.has(a))};
  const disjoint=(A,B)=>{const S=new Set(A);return B.every(b=>!S.has(b))};
  const shuffle=A=>{A=A.slice();for(let i=A.length-1;i>0;i--){let j=rnd(i+1);[A[i],A[j]]=[A[j],A[i]]}return A};
  function* comb(A,k,i=0,S=[]){if(k===0){yield S;return}for(let j=i;j<=A.length-k;j++)yield*comb(A,k-1,j+1,S.concat(A[j]))}
  function choose(n,k){let x=1n;for(let i=1;i<=k;i++)x=x*BigInt(n-i+1)/BigInt(i);return x}
  function b3(A){let S=new Set();for(let i=0;i<A.length;i++)for(let j=i;j<A.length;j++)for(let k=j;k<A.length;k++){let z=A[i]+A[j]+A[k];check(!S.has(z),"ordinary B3");S.add(z);st.tripleSums++}st.rows++}
  function triples(A){const M=new Map();for(const w of comb(A,3)){const z=sum(w);check(!M.has(z),"unique squarefree triple");M.set(z,w)}return M}
  function reserve(A,z){st.reservoirQueries++;const M=triples(A);for(const [v,u] of M){let w=M.get(z-v);if(w&&disjoint(u,w)){st.reservoirSuccess++;return u.concat(w)}}return null}
  function allWords(A,z){const M=triples(A),R=new Map();for(const [v,u] of M){let w=M.get(z-v);if(w&&disjoint(u,w)){const U=u.concat(w);R.set(key(U),U)}}return [...R.values()]}
  function centralCoverage(A,c,L){let D=[1n,0n,0n,0n,0n,0n,0n];for(const a of A)for(let j=6;j>=1;j--)D[j]|=D[j-1]<<BigInt(a);let mask=(1n<<BigInt(2*L+1))-1n;check(c-L>=0,"nonnegative range");let hit=((D[6]>>BigInt(c-L))&mask)===mask;st.centralIntervalTests++;st.centralIntegerCells+=2*L+1;if(hit)st.centralIntervalsCovered++;return hit}
  function moments(A,z){
    const H=allWords(A,z),h=6,n=A.length,M=BigInt(H.length);st.fibres++;st.hWords+=H.length;
    for(let r=1;r<=3;r++){const D=new Map();for(const w of H)for(const u of comb(w,r)){const t=key(u);D.set(t,(D.get(t)||0)+1)}for(const v of D.values()){check(BigInt(v)<=BigInt(n)**BigInt(h-r-3),"completion degree");st.degreeChecks++}}
    const C=Array(7).fill(0n);for(let i=0;i<H.length;i++)for(let j=0;j<H.length;j++)if(i!==j){let s=new Set(H[i]),r=H[j].filter(a=>s.has(a)).length;check(r<=h-4,"B3 overlap cap");C[r]++;st.overlapPairs++}
    for(const [u,v] of [[1n,2n],[1n,3n],[2n,3n],[1n,5n]]){
      let scaled=M*u**6n*v**6n;for(let r=0;r<=2;r++)scaled+=C[r]*u**BigInt(12-r)*v**BigInt(r);scaled-=M*M*u**12n;
      let bound=M*u**6n*v**6n;for(let r=1;r<=2;r++)bound+=M*choose(6,r)*BigInt(n)**BigInt(3-r)*u**BigInt(12-r)*v**BigInt(r);
      check(scaled>=0n&&scaled<=bound,"exact variance bound");st.varianceChecks++;
    }
  }
  function pairs(X,Y,L){let R=X.map((a,i)=>[a,Y[i]]),s=0,T=[];check(sum(X)===sum(Y)&&X.length===Y.length,"balanced driver pair");while(R.length){let i=R.findIndex(([a,b])=>(a-b)*s<=0);check(i>=0,"greedy sign");let [a,b]=R.splice(i,1)[0];s+=a-b;check(Math.abs(s)<=L,"partial-sum bound");st.partialSums++;T.push([a,b,s])}check(s===0,"return zero");return T}
  function trade(a,b,U,V,field){const X=[a,...U],Y=[b,...V];check(X.length===7&&Y.length===7&&distinct(X)&&distinct(Y)&&disjoint(X,Y)&&sum(X)===sum(Y),"squarefree primitive trade");st[field]++}
  function fibrePath(A,X,Y,U,V,C,c,L){
    st.fibrePathsAttempted++;
    const S=[...X,...U,...C],T=[...Y,...V,...C];check(distinct(S)&&distinct(T)&&sum(S)===sum(T),"same exact fibre");
    let W=omit(A,[...S,...T]),P=pairs(X,Y,L),current=S.slice(),buffer=U;
    if(!P.length){check(disjoint(U,V)&&sum(U)===sum(V),"reserve-only swap");st.fibrePathsCompleted++;return true}
    let count=0;
    for(let i=0;i<P.length;i++){let [a,b,d]=P[i],next=i===P.length-1?V:reserve(omit(W,buffer),c+d);if(!next)return false;
      const left=[a,...buffer],right=[b,...next];trade(a,b,buffer,next,"fibreTradeChecks");
      check(left.every(x=>current.includes(x))&&disjoint(current,right),"valid exchange");current=omit(current,left).concat(right);check(current.length===S.length&&distinct(current)&&sum(current)===sum(S),"intermediate fibre");buffer=next;count++;
    }
    check(key(current)===key(T)&&count<=S.length+1,"path endpoint");st.fibrePathsCompleted++;return true;
  }
  function latticePath(P,X,Y,c,L,F,field){
    const R=pairs(X,Y,L);if(!R.length)return true;let first=R[0],last=R[R.length-1];
    let U0=reserve(omit(P,[...F,first[0],first[1],last[0],last[1]]),c);if(!U0)return false;
    let prev=U0,coef=new Map();
    function add(x,v){coef.set(x,(coef.get(x)||0)+v)}
    for(let i=0;i<R.length;i++){
      const [a,b,d]=R[i],next=i+1===R.length?U0:reserve(omit(P,[...F,...prev,...U0,a,b,R[i+1][0],R[i+1][1]]),c+d);
      if(!next)return false;
      trade(a,b,prev,next,field);check(disjoint(prev,F)&&disjoint(next,F),"forbidden sites");
      for(let x of [a,...prev])add(x,1);for(let y of [b,...next])add(y,-1);prev=next;
    }
    for(let x of X)add(x,-1);for(let y of Y)add(y,1);check([...coef.values()].every(x=>x===0),"integral telescoping");return true;
  }
  function collisions(A,limit){let M=new Map(),out=[];for(let X of comb(shuffle(A),4)){let z=sum(X),Y=M.get(z);if(Y){check(disjoint(X,Y),"B3 four-word cancellation");out.push([X,Y]);if(out.length===limit)break}else M.set(z,X)}return out}
  for(const A of donors){b3(A);const L=A[A.length-1]-A[0],c=Math.round(6*sum(A)/A.length);centralCoverage(A,c,L);if(A.length>=43)check(centralCoverage(A,c,L),"full central reservoir without exclusions");
    for(const d of [0,Math.floor(L/7),-Math.floor(L/5)])moments(A,c+d);
    for(let r=1;r<=3;r++){let F=shuffle(A).slice(0,r);centralCoverage(omit(A,F),c,L)}
    if(A.length<61)continue;
    const U=reserve(A,c),V=reserve(omit(A,U),c);check(U&&V,"exclusive reserves");let B=omit(A,[...U,...V]);
    let C=shuffle(B).slice(0,2),cases=collisions(omit(B,C),6);check(cases.length===6,"actual four-word driver collisions");
    for(let i=0;i<cases.length;i++){
      let [X,Y]=cases[i];fibrePath(A,X,Y,U,V,[],c,L);fibrePath(A,X,Y,U,V,C,c,L);
      if(i<3){
        const P=omit(A,[...X,...Y]),F=shuffle(P).slice(0,2),M=4*A[A.length-1]+1,X1=X.map(a=>a+M),Y1=Y.map(a=>a+M);
        b3(P.concat(X1,Y1).sort((a,b)=>a-b));let oldL=P[P.length-1]-P[0];if(X1.every((a,j)=>Math.abs(a-Y1[j])<=oldL)){
          let x=X1.concat(X1),y=Y1.concat(Y1);if(latticePath(P,x,y,c,oldL,F,"crossScaleTradeChecks"))st.crossScalePaths++;
        }
        let x=X.concat(X,X),y=Y.concat(Y,Y);if(latticePath(A,x,y,c,L,F,"latticeTradeChecks"))st.latticePaths++;
      }
    }
    fibrePath(A,[],[],U,V,C,c,L);
  }
  for(let den=2;den<=12;den++)for(let num=1;num<den;num++)for(let r=1;r<=8;r++){
    let D=BigInt(den*r),U=BigInt(num),R=BigInt(r);check(BigInt(den)*(D**R-(D-U)**R)<=U*D**R,"sprinkling union at most q");st.sprinklingChecks++;
  }
  check(st.fibrePathsCompleted>=15&&st.crossScalePaths>=2&&st.latticePaths>=2,"nonvacuous native paths");return st;
}
console.log(JSON.stringify(regression()));
