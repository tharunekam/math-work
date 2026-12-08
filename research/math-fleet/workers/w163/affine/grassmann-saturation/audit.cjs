"use strict";
function run() {
  function check(x,msg){if(!x)throw Error(msg);}
  function pop(x){let c=0;while(x){x&=x-1;c++;}return c;}
  function parity(x){return pop(x)&1;}
  function toggle(S,x){if(S.has(x))S.delete(x);else S.add(x);}
  function edges(n){let e=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)e.push([i,j]);return e;}
  function planeList(d){
    const ed=edges(d), map=new Map();
    for(let a=1;a<1<<d;a++)for(let b=a+1;b<1<<d;b++){
      let w=0;
      ed.forEach(([i,j],k)=>{if((((a>>i)&(b>>j))^((a>>j)&(b>>i)))&1)w|=1<<k;});
      if(!map.has(w))map.set(w,[a,b]);
    }
    return [...map].sort((x,y)=>x[0]-y[0]);
  }
  function rankInsert(piv,v){
    while(v!==0n){let i=v.toString(2).length-1;if(piv.has(i))v^=piv.get(i);else{piv.set(i,v);return;}}
  }
  function bitParity(v){let x=0;while(v){x^=1;v&=v-1n;}return x;}
  let rankTables=[],monomialParityChecks=0,chartMonomials=0,pathChecks=0,commonCharts=0,projectionChecks=0;
  for(let d=3;d<=6;d++){
    const P=planeList(d),E=edges(d),n=P.length;
    check(n===((2**d-1)*(2**d-2))/6,"plane count");
    const cols=E.map((_,i)=>P.reduce((a,[w],j)=>a|(((w>>i)&1)?1n<<BigInt(j):0n),0n));
    let piv=new Map(),ranks=[];
    function go(i,left,v,deg){
      if(left===0){
        if(deg<d){check(bitParity(v)===0,"odd low monomial");monomialParityChecks++;}
        rankInsert(piv,v);return;
      }
      for(let j=i;j<=cols.length-left;j++)go(j+1,left-1,v&cols[j],deg);
    }
    for(let j=1;j<=d;j++){
      go(0,j,(1n<<BigInt(n))-1n,j);ranks.push(piv.size);
    }
    check(ranks[d-2]===n-1&&ranks[d-1]===n,"top ranks");
    rankTables.push({d,n,ranks});
  }
  // Chart polynomial ring: bitmask monomials, XOR addition, OR multiplication.
  for(let s=1;s<=5;s++){
    const q=edges(s), n=2*s+q.length, substitutions=[];
    for(let i=0;i<2*s;i++)substitutions.push(new Set([1<<i]));
    for(const [i,j] of q)substitutions.push(new Set([(1<<(2*i))|(1<<(2*j+1)),(1<<(2*i+1))|(1<<(2*j))]));
    function qIndex(i,j){if(i>j)[i,j]=[j,i];let z=q.findIndex(([a,b])=>a===i&&b===j);check(z>=0,"q");return 2*s+z;}
    function multiply(A,B){let C=new Set();for(let a of A)for(let b of B)toggle(C,a|b);return C;}
    function expand(pm){
      let Z=new Set([0]);for(let i=0;i<n;i++)if((pm>>i)&1)Z=multiply(Z,substitutions[i]);return Z;
    }
    const memo=new Map();
    for(let degree=0;degree<=2*s;degree++)for(let M=0;M<1<<(2*s);M++){
      if(pop(M)!==degree)continue;
      let D=[],S=[];for(let i=0;i<s;i++){let u=(M>>(2*i))&3;if(u===3)D.push(i);else if(u)S.push([i,u===1?0:1]);}
      let t=D.length+S.length,pm=0;
      if(!D.length){pm=M;}else if(!S.length){
        pm=(1<<(2*D[0]))|(1<<(2*D[D.length-1]+1));
        for(let j=1;j<D.length;j++)pm|=1<<qIndex(D[j-1],D[j]);
      }else{
        const [i,z]=S[0],last=D[D.length-1];
        pm=1<<(2*last+z);
        for(let j=1;j<S.length;j++)pm|=1<<(2*S[j][0]+S[j][1]);
        let prev=i;for(const j of D){pm|=1<<qIndex(prev,j);prev=j;}
      }
      let e=expand(pm),P=new Set([pm]);check(e.has(M),"leading monomial absent");
      for(const T of e){if(T===M)continue;check(pop(T)<degree,"non-lower term");check(memo.has(T),"missing predecessor");
        for(let i=0;i<s;i++)check(Boolean((T>>(2*i))&3)===Boolean((M>>(2*i))&3),"support mismatch");
        for(const z of memo.get(T))toggle(P,z);pathChecks++;
      }
      const cap=t+((D.length&&!S.length)?1:0);for(const z of P)check(pop(z)<=cap,"degree bound");
      let got=new Set();for(const z of P)for(const w of expand(z))toggle(got,w);
      check(got.size===1&&got.has(M),"symbolic representation");
      memo.set(M,P);chartMonomials++;
    }
  }
  // Verify existence of common chart with actual rank-two restricted maps.
  for(let d=3;d<=5;d++){
    const P=planeList(d);
    function det(a,b,l,m){return (parity(a&l)&parity(b&m))^(parity(a&m)&parity(b&l));}
    for(let i=0;i<P.length;i++)for(let j=i+1;j<P.length;j++){
      if(d===5&&(i*P.length+j)%17!==0)continue;
      const [a,b]=P[i][1],[c,e]=P[j][1];let ok=false;
      for(let l=1;l<1<<d&&!ok;l++)for(let m=l+1;m<1<<d&&!ok;m++)if(det(a,b,l,m)&&det(c,e,l,m))ok=true;
      check(ok,"no common chart");commonCharts++;
    }
  }
  // Projection image lower bound, exhaustive on small sampled X.
  let seed=20261208;
  function rnd(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0;}
  for(let m=3;m<=5;m++)for(let d=1;d<=Math.min(3,m);d++)for(let iter=0;iter<24;iter++){
    let X=[];for(let x=0;x<1<<m;x++)if(rnd()%3!==0)X.push(x);
    if(!X.length)X=[0];let N=X.length,best=0;let total=0,maps=0;
    function proj(rows){if(rows.length===d){let Y=new Map();for(const x of X){
      let y=0;rows.forEach((l,i)=>{y|=parity(l&x)<<i;});Y.set(y,(Y.get(y)||0)+1);}
      best=Math.max(best,Y.size);for(const a of Y.values())total+=a*a;maps++;return;}
      for(let l=0;l<1<<m;l++)proj([...rows,l]);}
    proj([]);check(total*2**d===maps*(N*2**d+N*(N-1)),"collision expectation");
    check(best*(2**d+N-1)>=N*2**d,"projection Cauchy bound");projectionChecks++;
  }
  return {rankTables,monomialParityChecks,chartMonomials,pathChecks,commonCharts,projectionChecks};
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(run()));
