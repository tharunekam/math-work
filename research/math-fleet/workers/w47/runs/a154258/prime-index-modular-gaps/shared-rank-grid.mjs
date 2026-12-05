// Integer identities and full two-index rank-intersection densities.
function assert(p,m){if(!p)throw new Error(m);}
function gcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b)[a,b]=[b,a%b];return a;}
function isPrime(n){if(n<2)return false;for(let d=2;d*d<=n;d++)if(n%d===0)return false;return true;}
function primeFactor(n){for(let d=2n;d*d<=n;d++)if(n%d===0n)return d;return n;}
function largeFactor(n){n=Math.abs(n);if(!n)return true;for(const p of [2,3,5])while(n%p===0)n/=p;return n>1;}
function fibTable(n){const f=[0n,1n];while(f.length<=n+2)f.push(f.at(-1)+f.at(-2));return f;}
function identities(){
  const ranks=[7,11,13,17,19,23,29,31],f=fibTable(1000);
  const luc=n=>n===0?2n:f[n-1]+f[n+1];
  const blocks=ranks.map(l=>({l,minus:primeFactor(f[l]),plus:primeFactor(luc(l))}));
  let checks=0;
  for(const k of [4,7,12,21,37])for(let s=0;s<=6*k;s+=2){
    const v=12*k,lin=f[v]-f[s],d=(v-s)/2,u=(v+s)/2;
    assert(lin===(d%2===0?f[d]*luc(u):f[u]*luc(d)),'linear identity');
    for(const b of [2,7,10])for(let t=2+(b%2);t<=3*k;t+=2){
      const sq=f[b]**2n-f[t]**2n,abs=sq<0n?-sq:sq;
      assert(abs===f[Math.abs(b-t)]*f[b+t],'square identity');
      for(const {l,minus,plus} of blocks){
        const S=s%4===0 ? (v-s)%l===0 : (v+s)%l===0;
        const T=(v-s)%l===0;
        const U=(t-b)%l===0 || (t+b)%l===0;
        assert((lin%minus===0n)===S && (lin%plus===0n)===T,'ordinary local equivalence');
        assert((sq%minus===0n)===U && (sq%plus===0n)===U,'square local equivalence');
        if(U&&(S||T)){
          const q=S?minus:plus, candidate=lin+sq;
          assert(candidate%q===0n && q<candidate,'proper divisor');
        }
        checks++;
      }
    }
  }
  return {blocks:blocks.map(({l,minus,plus})=>[l,minus.toString(),plus.toString()]),exact_pair_prime_checks:checks};
}
function count(k,b){
 const v=12*k;
 let eligible=0,shared=0,qualifying=0,lin0=0,lin2=0;
 for(let s=0;s<=6*k;s++)for(let t=2;t<=3*k;t++){
   if(((b%3!==0)+(s%3!==0)+(t%3!==0))%2!==1)continue;
   eligible++;
   if(s%2 || (t-b)%2)continue;
   qualifying++;
   let w=(t-b)*(t+b);
   let hit=s%4===0?largeFactor(gcd((v-s)/4,w)):
      largeFactor(gcd((v-s)/2,w))||largeFactor(gcd((v+s)/2,w));
   if(hit){shared++;if(s%4===0)lin0++;else lin2++;}
 }
 let surv0=1,surv2=1;
 for(let l=7;l<=50000;l+=2)if(isPrime(l)){
   const nu=b%l===0?1:2, mu=k%l===0?1:2;
   surv0*=1-nu/(l*l);surv2*=1-nu*mu/(l*l);
 }
 return {k,b,odd_pairs:eligible,qualified_even_s_matching_parity:qualifying,common_factor_pairs:shared,
    s0_mod4_hits:lin0,s2_mod4_hits:lin2,measured_fraction:shared/eligible,
    euler_prediction_ranks_through_50000:((1-surv0)+(1-surv2))/8};
}
function row(k){
 const smooth=new Set();
 for(let u=1;u<=3*k;u*=2)for(let v=1;u*v<=3*k;v*=5)if((u*v)%3===2)smooth.add(u*v);
 const good=[],near=[];
 for(let j=0;j<k;j++)if(!largeFactor(3*(k-j)-1)){good.push(j);if(2*j<=k)near.push(j);}
 assert(good.length===smooth.size,'smooth classification');
 return {k,all_surviving_indices:good.length,first_half_surviving_indices:near.length};
}
function results(){return {exact:identities(),rectangles:[[35,2],[100,7],[210,3],[521,5]].map(z=>count(...z)),
  fixed_rows:[100,1000,10000,100000,1000000].map(row)};}

console.log(JSON.stringify(results(),null,2));
