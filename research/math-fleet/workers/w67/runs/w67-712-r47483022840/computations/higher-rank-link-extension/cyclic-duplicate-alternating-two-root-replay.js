function replay(){
 const assert=(v,msg)=>{if(!v)throw Error(msg)};
 function* comps(n,k,p=[]){if(k===1){yield [...p,n];return}for(let i=0;i<=n;i++)yield* comps(n-i,k-1,[...p,i]);}
 const fac=n=>{let f=1n;for(let i=2;i<=n;i++)f*=BigInt(i);return f};
 function old(c,m){let q=c.length;for(let j=0;j<q;j++){let s=0,i=0;for(;i<m;i++){s+=c[(j+i)%q];if(s<i+2)break}if(i===m)return true}return false}
 function missing(c,m,J,L){let q=c.length;for(let j=0;j<q;j++){if(c[j]===m){if(J[j]&&c[(j+m)%q]===1)return true;for(let d=1;d<m;d++)if(J[j]&&(d<m-1||L[j])&&c[(j+d)%q]===1)return false}if(L[j]&&c[j]===m-1&&c[(j+m-1)%q]===2)return true}return old(c,m)}
 let counts={simplex_masks:0,simplex_occupancies:0,simplex_weighted_polynomials:0,ordered_occupancy_terms:0,rank_five_profiles:0,higher_rank_periodic_profiles:0,quartic_sign_checks:0};
 function words(m,x,J,L){const q=x.length,ids=x.map((v,i)=>v===0n?-1:i).filter(i=>i>=0);let P=0n,P0=0n;
 for(const a of comps(m+1,ids.length)){let c=Array(q).fill(0),w=fac(m+1);for(let i=0;i<a.length;i++){c[ids[i]]=a[i];w/=fac(a[i]);}for(let i=0;i<a.length;i++)w*=x[ids[i]]**BigInt(a[i]);if(old(c,m))P0+=w;if(missing(c,m,J,L))P+=w;counts.ordered_occupancy_terms++}
 return [P0,P]}
 const all=[true,true,true,true];
 for(let mask=0;mask<81;mask++){let s=mask,a=[];for(let j=0;j<4;j++){a.push(s%3);s=Math.floor(s/3)}let J=a.map(v=>v>0),L=a.map(v=>v===2);
 counts.simplex_masks++;
 for(const c of comps(5,4)){assert([...comps(4,4)].some(f=>f.every((v,i)=>v<=c[i])&&missing(f,3,J,L)),"simplex no obstruction");counts.simplex_occupancies++}
 for(const x of [[1n,1n,1n,1n],[1n,2n,3n,4n],[0n,2n,1n,3n],[21n,20n,10n,13n]]){
 let [P0,P]=words(3,x,J,L),E=P0;for(let j=0;j<4;j++){let a=x[j],b=x[(j+1)%4],c=x[(j+2)%4],d=x[(j+3)%4];if(J[j])E-=4n*a**3n*(b-d);if(L[j])E-=4n*a**3n*c;}
 for(let j=0;j<2;j++)if(L[j]||L[j+2])E+=6n*x[j]**2n*x[j+2]**2n;
 assert(P===E,"simplex duplicate count");counts.simplex_weighted_polynomials++;
 }}
 assert(words(3,[1n,1n,1n,1n],all,all)[1]===104n,"simplex bound");
 for(const q of [6,8,10,12])for(const [a,b] of [[27n,5n],[5n,1n],[4n,2n],[1n,1n],[32n,0n]]){
 let den=(a+b)/2n;if((a+b)%2n)throw Error("denominator");
 let x=Array.from({length:q},(_,j)=>j%2===0?a:b),J=x.map(()=>true),L=x.map((_,j)=>j%2===0&&a>2n*b);
 let [P0,P]=words(4,x,J,L);let g=a**4n*b+b**4n*a+(a>2n*b?a**4n*b-2n*a**3n*b*b:0n);
 assert(P0===BigInt(q)*256n*den**5n,"rank five base");assert(P===P0-BigInt(q/2)*5n*g,"rank five edited");
 if(a===27n&&b===5n){assert(P===BigInt(q)*515135237n*den**5n/2097152n,"rank five rational");}
 counts.rank_five_profiles++;
 }
 assert(515135237n*162n<39797n*2097152n,"strict rank five improvement");
 // Verify the derivative numerator at endpoints and a rational bracket.
 function H(a,b){return 2n*b**4n-12n*a*b**3n+6n*a*a*b*b+4n*a**3n*b-a**4n}
 assert(H(0n,1n)>0n&&H(1n,2n)<0n&&H(186n,1000n)>0n&&H(187n,1000n)<0n,"quartic bracket");counts.quartic_sign_checks=4;
 for(let h=3;h<=7;h++){let m=2*h,q=3*h,den=BigInt(m+1),a=BigInt(2*h*h),b=BigInt(h),d=h===3?1:2;
 let x=Array.from({length:q},(_,j)=>j%h===0?a:j%h===d?b:0n),J=x.map(v=>v>0n),L=x.map(()=>false);
 let [P0,P]=words(m,x,J,L),mn=BigInt(m),an=a**mn,bn=b**mn;
 let extra=(h===3?1n:2n)*a*bn;
 assert(P0===BigInt(q)*mn**mn*den**BigInt(m+1),"higher rank base");
 assert(P===P0-BigInt(q/h*(m+1))*(an*(mn*den-2n*a)+extra),"higher rank two-root gain");
 assert(extra>0n,"strict extra");counts.higher_rank_periodic_profiles++;
 }
 return counts;
}
console.log(JSON.stringify(replay()));
