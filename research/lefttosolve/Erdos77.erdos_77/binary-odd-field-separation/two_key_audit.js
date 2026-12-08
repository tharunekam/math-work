function auditTwoKeyWalsh(){
  function check(x,s){if(!x)throw Error(s);}
  function pop(n){let t=0;while(n){n&=n-1;t++;}return t;}
  function rank(m,p){
    if(!m.length)return 0;const A=m.map(r=>r.map(v=>(v%p+p)%p));let d=0;
    for(let c=0;c<A[0].length&&d<A.length;c++){let i=d;while(i<A.length&&!A[i][c])i++;if(i===A.length)continue;
      [A[d],A[i]]=[A[i],A[d]];const v=A[d][c];
      for(let j=d+1;j<A.length;j++){const u=A[j][c];if(u)for(let t=c;t<A[j].length;t++)A[j][t]=(v*A[j][t]-u*A[d][t]+p*p)%p;}d++;
    }return d;
  }
  function labels(t,q){const A=[];for(let i=0;i<t;i++)A.push(i%q);for(let i=0;i<t-1;i++){const j=i+rand()%(t-i);[A[i],A[j]]=[A[j],A[i]];}return A;}
  let seed=372723;function rand(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0;}
  function signBit(x){return x?-1:1;}
  const out={xor_assignment_count:0,observed_output_count:0,kernel_cases:0,sign_product_entries:0,prime_rank_factorizations:0,rectangular_cap_tests:0,stirling_expectations:0,largest_excess_scaled_by_k:'0',first_moment_checks:0};
  for(let a=1;a<=4;a++)for(let c=1;c<=4;c++)for(let h=1;h<=a;h++)for(let e=1;e<=c;e++){
    const len=a*e+h*c;if(len>17)continue;
    const A=labels(a,h),B=labels(c,e),freq=new Map();for(let f=0;f<2**len;f++){
      let y=0;for(let x=0;x<a;x++)for(let z=0;z<c;z++){
        const v=(f>>>(x*e+B[z]) ^ f>>>(a*e+A[x]*c+z))&1;y|=v<<(x*c+z);
      }
      freq.set(y,1+(freq.get(y)||0));out.xor_assignment_count++;
    }
    const image=len-h*e;
    check(freq.size===2**image&&[...freq.values()].every(v=>v===2**(h*e)),'kernel fibers');
    out.observed_output_count+=freq.size;out.kernel_cases++;
  }
  for(let t=2;t<=36;t++)for(let Q=1;Q<=Math.min(t,6);Q++){
    const alpha=labels(t,Q),beta=labels(t,Q);
    const row=Array.from({length:t},rand),col=Array.from({length:t},rand),rl=Array.from({length:Q},rand),cl=Array.from({length:Q},rand);
    const sU=(x,d)=>signBit(pop(row[x]&cl[d])%2),sV=(a,y)=>signBit(pop(rl[a]&col[y])%2);
    const P=Array.from({length:t},(_,x)=>Array.from({length:Q*Q},(_,z)=>alpha[x]===Math.floor(z/Q)?sU(x,z%Q):0));
    const T=Array.from({length:Q*Q},(_,z)=>Array.from({length:t},(_,y)=>beta[y]===z%Q?sV(Math.floor(z/Q),y):0));
    const H=P.map((r,x)=>Array.from({length:t},(_,y)=>{const v=r.reduce((s,p,z)=>s+p*T[z][y],0);check(v===sU(x,beta[y])*sV(alpha[x],y),'sign product');out.sign_product_entries++;return v;}));
    for(const p of [3,5,7,11]){
      const rp=rank(P,p),rt=rank(T,p),rh=rank(H,p),adj=H.map(r=>r.map(v=>(1-v)/2));
      check(rh>=rp+rt-Q*Q&&rh<=Math.min(rp,rt)&&rank(adj,p)+1>=rh,'matrix ranks');out.prime_rank_factorizations++;
      if(t===Q*Q){const blockP=Array.from({length:Q},(_,a)=>rank(row.map((_,i)=>i).filter(x=>alpha[x]===a).map(x=>Array.from({length:Q},(_,d)=>sU(x,d))),p)).reduce((a,b)=>a+b,0);
        const blockT=Array.from({length:Q},(_,d)=>rank(Array.from({length:Q},(_,a)=>col.map((_,i)=>i).filter(y=>beta[y]===d).map(y=>sV(a,y))),p)).reduce((a,b)=>a+b,0);
        check(rp===blockP&&rt===blockT,'block factor ranks');out.rectangular_cap_tests++;}
    }
  }
  const maxK=128,St=Array.from({length:maxK+1},()=>Array(maxK+1).fill(0n));St[0][0]=1n;
  for(let a=1;a<=maxK;a++)for(let h=1;h<=a;h++)St[a][h]=St[a-1][h-1]+BigInt(h)*St[a-1][h];
  let peak=0n;
  for(const k of [12,16,20,24,28,32,40,48,56,64,80,96,112,128]){
    let Q=1n;while(Q**12n<(1n<<BigInt(3*k))*BigInt(k)**4n)Q*=2n;
    const ways=Array.from({length:k+1},(_,a)=>{
      let fall=1n;const row=[];for(let h=0;h<=a;h++){if(h)fall*=Q-BigInt(h-1);row.push(St[a][h]*fall);}check(row.reduce((x,y)=>x+y,0n)===Q**BigInt(a),'occupancy mass');return row;
    });
    for(let a=0;a<=k;a++){const c=k-a;
      let num=0n;for(let h=0;h<=a;h++)for(let e=0;e<=c;e++)num+=ways[a][h]*ways[c][e]*(1n<<BigInt((a-h)*(c-e)));
      const den=Q**BigInt(k),ex=(num-den)*BigInt(k);if(k>=96)check(ex<=den,'finite expectation <=1+1/k');
      const scaled=ex*1000000n/den;if(scaled>peak)peak=scaled;
      out.stirling_expectations++;
      out.first_moment_checks+=Number(ex<=den);
    }
  }
  out.largest_excess_scaled_by_k=(Number(peak)/1e6).toString();return out;
}
console.log(JSON.stringify(auditTwoKeyWalsh(),null,2));
