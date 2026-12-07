function replay(){
  const choose=(n,k)=>{if(k<0||k>n)return 0;let a=1;for(let i=1;i<=k;i++)a=a*(n-i+1)/i;return a};
  const subsets=(n,k)=>{let out=[];function go(i,a){if(a.length===k){out.push(a.slice());return}for(let j=i;j<=n-(k-a.length);j++){a.push(j);go(j+1,a);a.pop()}}go(0,[]);return out};
  const union=(a,b)=>[...new Set([...a,...b])];
  const E=(w,b)=>{let c=Array(b+1).fill(0);c[0]=1;for(const x of w)for(let i=b;i>0;i--)c[i]+=x*c[i-1];return c[b]};
  const assert=(x,m)=>{if(!x)throw Error(m)};
  let cases=0,pairs=0,pointwise=0,physical=0;
  for(let L=2;L<=7;L++)for(let a=2;a<=L;a++)for(let H=1;H<=2;H++)for(let m=0;m<=2;m++){
    let S=subsets(L,a), w=Array(m).fill(H+1);
    for(let b=0;b<=Math.min(5,2*L+m);b++){
      let out0=0,out1=0,in0=0,in1=0;
      for(const A of S)for(const B of S){
        pairs++;
        let u=union(A,B), d=Array(2*L).fill(H);
        const safe=(x,y)=>d.filter((_,i)=>i<L?!x.includes(i):!y.includes(i-L)).concat(w);
        const d0=E(safe(A,B),b),d1=E(safe(u,[]),b);
        assert(d1>=d0,"outside monotonicity");out0+=d0;out1+=d1;
        for(let z=0;z<L;z++){
          const c0=E(safe(union(A,[z]),union(B,[z])),b),c1=E(safe(u,[z]),b);
          assert(c1>=c0,"inside monotonicity");in0+=c0;in1+=c1;pointwise++;
        }
      }
      let formula=0;
      for(let j=Math.max(0,2*a-L);j<=a;j++)formula+=choose(L,a)*choose(a,j)*choose(L-a,a-j)*E(Array(2*L-2*a+j).fill(H).concat(w),b);
      assert(out1===formula,"hypergeom");
      assert(out0===choose(L,a)**2*E(Array(2*L-2*a).fill(H).concat(w),b),"unaligned");
      // independently enumerate distinct outside colours, checking type maps at both roots.
      if(L<=4 && H===1 && m<=1 && b<=3){
        const outside=Array.from({length:2*L+2*m},(_,i)=>i<2*L?i:2*L+Math.floor((i-2*L)/2));
        let f=[0,0,0,0];
        for(const A of S)for(const B of S)for(const T of subsets(outside.length,b)){
          let types=T.map(x=>outside[x]);if(new Set(types).size!==b)continue;
          const legal=(x,y)=>types.every(t=>t<L?!x.includes(t):t<2*L?!y.includes(t-L):true);
          physical++;
          f[0]+=+legal(A,B); f[1]+=+legal(uFor(A,B),[]);
          for(let z=0;z<L;z++){physical++;f[2]+=+legal(union(A,[z]),union(B,[z]));f[3]+=+legal(uFor(A,B),[z]);}
        }
        function uFor(A,B){return union(A,B)}
        assert(f[0]===out0&&f[1]===out1&&f[2]===in0&&f[3]===in1,"explicit outside colours");
      }
      cases++;
    }
  }
  // explicit rank-six coefficients in units t^6/27, h=3, L=3, n=k=10.
  // Two outside singletons: 9 and 22; one inside/one outside: 7 and 10.
  let A=subsets(3,2), o=[0,0], ins=[0,0];
  for(let a of A)for(let b of A){
    o[0]+=choose(7-a.length-b.length,2);
    o[1]+=choose(7-union(a,b).length,2);
    for(let z=0;z<3;z++){ins[0]+=7-union(a,[z]).length-union(b,[z]).length;ins[1]+=7-union(a,b).length-1;}
  }
  assert(o[0]===27&&o[1]===66&&ins[0]===63&&ins[1]===90,"rank6");
  const B=[85,63,32];assert(E([2,2,1,1,1,1,1],4)===B[0]&&E([2,2,2,1,1,1],3)===B[1]&&E([2,2,2,2,1],2)===B[2],"single repeat");
  let numerator=720*209+10*(360*85+120*63+30*32)+6480;
  assert(numerator===548160,"numerator");
  return {cases,pairs,pointwise,physical,rank6:{outsideCodes:o,oneInsideCodes:ins,groupAlignedCoefficient:"81/27",groupCyclicCoefficient:"49/27",numerator,denominator:999990,improvementNumerator:2560},scope:"Exact finite counting regression; no Lean compiler invoked."}
}
console.log(JSON.stringify(replay(),null,2));
