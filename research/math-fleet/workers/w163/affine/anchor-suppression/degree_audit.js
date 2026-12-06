function audit(){
  let seed=0x9e3779b9;const rand=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0};
  const parity=x=>{x^=x>>>16;x^=x>>>8;x^=x>>>4;return (0x6996>>>(x&15))&1};
  const wt=x=>{let r=0;while(x){r++;x&=x-1}return r};
  function degree(f,n){const a=Uint8Array.from(f);for(let j=0;j<n;j++)for(let x=0;x<a.length;x++)if(x&(1<<j))a[x]^=a[x^(1<<j)];let d=0;for(let x=0;x<a.length;x++)if(a[x])d=Math.max(d,wt(x));return d}
  let maps=0,diagonal=0,polyChecks=0,strictBudget=0,parityChecks=0,extensions=0,allAnchorMaps=0,allAnchorExtensions=0,nonlinearMaps=0,closedTests=0,supportChecks=0,maximalTests=0,badPlanes=0,positiveBadBounds=0;
  function check(m,d,h,structured){
    const N=1<<m,H=1<<h,C=1<<(m-h),B=(2*d-1)*(H-1);
    // Generate vector polynomial via elementary diagonal-zero syzygies.
    const ell=new Uint32Array(N),terms=2*m+8;
    for(let i=0;i<terms;i++){
      let a=rand()%m,b=rand()%m;if(a===b){i--;continue}
      let mon=0;const q=rand()%d;
      for(let j=0;j<q;j++)mon|=1<<(rand()%m);
      if(structured&&h>0)mon|=1<<(h+rand()%(m-h));
      if(wt(mon)>d-1)continue;
      for(let x=0;x<N;x++)if((x&mon)===mon)ell[x]^=(((x>>b)&1)<<a)^(((x>>a)&1)<<b);
    }
    maps++;for(let x=0;x<N;x++){if(parity(ell[x]&x))throw Error("diagonal");diagonal++}
    let maxdeg=0;for(let j=0;j<m;j++)maxdeg=Math.max(maxdeg,degree(Array.from(ell,x=>(x>>j)&1),m));if(maxdeg>d)throw Error("ell degree");if(maxdeg>2)nonlinearMaps++;
    let additive=true;for(let u=0;u<H;u++)for(let v=0;v<H;v++)if((ell[u]^ell[v]^ell[u^v])!==0)additive=false;
    if(!additive)return;
    let allAnchor=true;
    if(m<=7){for(let u=0;u<N;u++)for(let v=0;v<N;v++){const D=ell[u]^ell[v]^ell[u^v];if(D&&!parity(D&u)&&!parity(D&v))allAnchor=false;}if(allAnchor)allAnchorMaps++;}else allAnchor=false;
    const good=new Uint8Array(C).fill(1);let budget=0;
    for(let u=1;u<H;u++){let P=new Uint8Array(C),Q=new Uint8Array(C);
      for(let x=0;x<C;x++){let z=x<<h,D=ell[u]^ell[z]^ell[u^z];P[x]=parity(D&u);Q[x]=parity(D&z);
        if(P[x]!==parity((ell[z]^ell[u^z])&u)||Q[x]!== (parity(ell[u]&z)^parity(ell[u^z]&u)))throw Error("diag identities");
        good[x]&=1^ (P[x]|Q[x]);}
      let p=degree(P,m-h),q=degree(Q,m-h);if(p>d-1||q>d)throw Error("degree bound");budget+=p+q;polyChecks+=2;
    }
    if(good[0]!==1)throw Error("zero solution");let count=good.reduce((a,b)=>a+b,0);
    if(budget<m-h){parityChecks++;if(count%2||count<2)throw Error("parity extension");}
    if(B<m-h){strictBudget++;if(count<2)throw Error("nominal extension");}
    for(let x=1;x<C;x++)if(good[x]){extensions++;let z=x<<h;let cross=true;for(let u=0;u<H;u++)if(ell[u]^ell[z]^ell[u^z])cross=false;
      if(allAnchor&&!cross)throw Error("suppression implication");
      if(cross){if(allAnchor)allAnchorExtensions++;let S=Array.from({length:2*H},(_,i)=>(i%H)^(i>=H?z:0));for(let u of S)for(let v of S){if(ell[u]^ell[v]^ell[u^v])throw Error("closure");closedTests++;}}
    }
    // Full-space support and bad-direction lower bound, including exact maximality check.
    let support=H,extendible=false;const planes=new Set();
    for(let z=H;z<N;z++){let good=true,cross=true,first=0;
      for(let u=1;u<H;u++){let D=ell[u]^ell[z]^ell[u^z];if(D){cross=false;if(!first)first=u;}if(parity(D&u)||parity(D&z))good=false;}
      if(cross)extendible=true;
      if(good){support++;if(first)planes.add(first+":"+Math.min(z,z^first));}
    }
    if(B<=m){supportChecks++;if(support<2**(m-B))throw Error("support bound");}
    if(!extendible){maximalTests++;badPlanes+=planes.size;if(2*planes.size<support-H)throw Error("plane multiplicity");
      if(B<=m){let lb=Math.max(0,Math.ceil((2**(m-B)-H)/2));if(lb>0)positiveBadBounds++;if(planes.size<lb)throw Error("partial suppression bound");}
    }
  }
  for(let d=1;d<=5;d++)for(let h=0;h<=3;h++)for(let t=0;t<20;t++){const m=Math.max(h+1,Math.min(10,3+rand()%8));check(m,d,h,t%2===0);}
  // Exact-suppression maps with nonzero quadratic defect.
  for(let m=3;m<=7;m++){const N=1<<m,ell=Array.from({length:N},(_,u)=>((u&1)===0&&(u&2)!==0)?1:0);for(let u=0;u<N;u++)for(let v=0;v<N;v++){const D=ell[u]^ell[v]^ell[u^v];if(D&&!parity(D&u)&&!parity(D&v))throw Error("rank-one control");}}
  return {maps,diagonal,polyChecks,strictBudget,parityChecks,extensions,allAnchorMaps,allAnchorExtensions,nonlinearMaps,closedTests,supportChecks,maximalTests,badPlanes,positiveBadBounds};
}
function targeted(){
  const parity=x=>{x^=x>>>16;x^=x>>>8;x^=x>>>4;return (0x6996>>>(x&15))&1};
  let targetedMaps=0,targetedPoints=0,targetedPlanes=0,targetedPositiveBounds=0;
  for(let m=5;m<=13;m+=2)for(let d=2;d<=Math.min(5,m-2);d++){
    const N=1<<m;
    const ell=x=>{
      let y=0;
      if(x&1)for(let i=1;i<m;i+=2){if(x&(1<<i))y^=1<<(i+1);if(x&(1<<(i+1)))y^=1<<i;}
      // Extra term independent of bit zero. It vanishes at e0 and preserves diagonal.
      if(d>2){let mon=0;for(let j=3;j<=d+1;j++)mon|=1<<j;
        if((x&mon)===mon)y^=((x&2)<<1)^((x&4)>>1);}
      return y;
    };
    let n=0;for(let z=0;z<N;z++){let D=ell(1)^ell(z)^ell(z^1);
      if(parity(ell(z)&z)||parity(D&1)||parity(D&z)||((D===0)!==(z<2)))throw Error("symplectic maximal line");
      if(z>=2)n++;targetedPoints++;
    }
    const B=2*d-1,planes=n/2;
    if(B<m-1){targetedPositiveBounds++;if(planes<Math.ceil((2**(m-B)-2)/2))throw Error("targeted positive bound");}
    targetedMaps++;targetedPlanes+=planes;
  }
  return {targetedMaps,targetedPoints,targetedPlanes,targetedPositiveBounds};
}
console.log(JSON.stringify({...audit(),...targeted()}));
