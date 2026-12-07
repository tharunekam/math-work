// Independently enumerate allocations of the three l factors, distinguished
// exponent and wheel prime positions. Work with prime-power residue sets.
const W=360360,P=[2,3,5,7,11,13],M=[8,9,5,7,11,13],J=new Set([1,2,3,4,5,6,8,9,10,12,18,20,24]);
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
function pow(a,e,m){let x=1;a%=m;while(e){if(e%2)x=x*a%m;a=a*a%m;e=Math.floor(e/2)}return x}
function parts(n,cap=n){if(n===0)return [[]];let v=[];for(let i=Math.min(n,cap);i>=1;i--)for(const r of parts(n-i,i))v.push([i,...r]);return v}
// Only the exponent modulo phi is required for units. For nonunits, an
// exponent other than 1 is at least 16, so the prime-power residue is zero.
function residues(l,exps,ps){for(const m of M){const phi=m===8?4:m===9?6:m-1;
 let x=1,free=0;for(let i=0;i<ps.length;i++){let [c,a]=exps[i],e=(c*pow(l,a,phi)-1+phi)%phi,p=ps[i]===-1?l:ps[i];if(p===0){free=gcd(free,e);continue}if(gcd(p,m)>1){x=x*(a===0?p%m:0)%m}else{x=x*pow(p,e,m)%m}}
 // The product of the images of unit power maps is the image for their gcd.
 let target=(2*(1-pow(l,3,m))+2*m)%m,ok=false;for(let u=1;u<m;u++)if(gcd(u,m)===1&&x*pow(u,free,m)%m===target){ok=true;break}if(!ok)return false;
 }return true}
function assign(S,k){let out=[];function go(i,v,remaining){if(i===k){if(!remaining.length)out.push(v);return}if(k-i>remaining.length)go(i+1,[...v,0],remaining);for(let j=0;j<remaining.length;j++)go(i+1,[...v,remaining[j]],remaining.filter((_,t)=>t!==j))}go(0,[],S);return out}
let count={units:0,mod4_pass:0,wheel:0,fermat_pass:0,fixed_wheel:0,fixed_fermat:0,l_divides_r:0,l_not_divides_r:0},fixed=[];
for(let a=1;a<W;a++){if(gcd(a,W)!==1)continue;count.units++;if(a%4!==1)continue;count.mod4_pass++;let l=a+W,S=P.filter(p=>2*(pow(l,3,p)-1)%p===0),wheel=false,fw=false,fd=false,ld=false,lu=false;
 for(let t=0;t<=3;t++)for(const part of parts(3-t)){let E=[[2,t],...part.map(b=>[1,b])];if(E.length<S.length)continue;for(const ps of assign(S,E.length)){if(!residues(l,E,ps))continue;wheel=true;if(ps.every(Boolean))fw=true;
 if(!ps[0]||!J.has(ps[0]-2)){lu=true;if(ps.every(Boolean)){fd=true;fixed.push([a,ps[0],ps.slice(1).sort((x,y)=>x-y)])}}
 for(let i=0;i<ps.length;i++)if(ps[i]===0){let xs=ps.slice();xs[i]=-1;if(residues(l,E,xs))ld=true}
 }}if(wheel)count.wheel++;if(fw)count.fixed_wheel++;if(fd)count.fixed_fermat++;if(lu)count.l_not_divides_r++;if(ld)count.l_divides_r++;if(lu||ld)count.fermat_pass++;
}
const unique=new Set(fixed.map(x=>JSON.stringify(x)));let types={};for(const s of unique){let x=JSON.parse(s);let k=x[1]+'*'+x[2].reduce((a,b)=>a*b,1);types[k]=(types[k]||0)+1}
console.log(JSON.stringify({classes:count,fixed_types:types,unique_fixed_rows:unique.size}));
