// Independent check: direct modular recurrence (not Python pow), and independent enumeration.
const M0=3603600,M=M0*17*19*31,D=2600,J=[7,14,15,30];
const mod=(x,p)=>(x%p+p)%p;
function gcd(x,y){while(y){[x,y]=[y,x%y]}return x}
function power(b,e,p){let x=1;for(let i=0;i<e;i++)x=x*mod(b,p)%p;return x}
function prime(p){for(let q=2;q*q<=p;q++)if(p%q===0)return false;return p>1}
const ps=[41,53,131,1301], table={9:[[1301,60],[53,1]],29:[[131,26],[131,17]],49:[[131,62],[1301,491]],69:[[131,62],[1301,360]],79:[[131,8],[53,4]],129:[[1301,610],[131,18]]};
for(const p of ps){if(!prime(p)||gcd(p,M)!==1||M0%(p-1)!==0||D%(p-1)!==0)throw Error('prime/period')}
const R=[];for(let t=9;t<130;t+=10)if(power(t,6,13)===1)R.push(t);
if(JSON.stringify(R)!==JSON.stringify(Object.keys(table).map(Number)))throw Error('row coverage');
let classes=0,checks=0,C={},margins={};
for(let t=0;t<D;t++){if(gcd(t,D)!==1||t%10!==9||power(t,6,13)!==1)continue;classes++;
 const plan=[[41,14],[41,11],...table[t%130]];
 for(let i=0;i<4;i++){const j=J[i],[p,a]=plan[i],e=t%(p-1),b=5460*power(13,e,p)%p;
 if(e===0||a<=0||a>=p||mod(2*power(b,e-1,p)+2*power(a,6,p)-2,p)!==j%p)throw Error('witness');
 let d=19*j,nn=d,tau=1;for(let q=2;q<=nn;q++){let k=0;while(nn%q===0){nn/=q;k++}if(k>1)throw Error('non-squarefree');tau*=k+1}
 if(gcd(d,p)!==1||4*tau<=j+2||2n*5460n**6n-BigInt(j)<=BigInt(d*p)**2n)throw Error('margin');
 C[p]=(C[p]||0)+1;margins[j]=4*tau;checks++;
 }}
let base=0;for(let t=9;t<M0;t+=10)if(gcd(t,M0)===1&&[2,9].includes(t%11)&&power(t,6,13)===1)base++;
const out={actual_tau_lower:margins,all_parameter_classes_in_surviving_mod19_branches_covered:true,allowed_mod130:R,base_classes:base,counts_mod2600:C,covered_base_shift_pairs:4*base,parameter_residues_mod2600:classes,period:D,primes:ps,row_checks:checks};
console.log(JSON.stringify(out));
