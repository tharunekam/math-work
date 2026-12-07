const W=360360,M=2*W*17*5;
function gcd(a,b){a=Math.abs(a);while(b){[a,b]=[b,a%b]}return a}
function pow(a,b,m){let x=1;a%=m;while(b){if(b%2)x=x*a%m;a=a*a%m;b=Math.floor(b/2)}return x}
function tau(n){let t=1;for(let p=2;p*p<=n;p++){let e=0;while(n%p===0){n/=p;e++}t*=e+1}return t*(n>1?2:1)}
let wheel_units=0,fixed_patterns=Array(6).fill(0),patterns=[[11,0],[2,2],[3,1],[5,1],[7,1],[13,1]];
for(let a=1;a<W;a++)if(gcd(a,W)===1){wheel_units++;for(let i=0;i<patterns.length;i++){let [p,k]=patterns[i],B=5460*(k===0?p:pow(p,k*(60+a%60),W));let pass=(2*pow(B,60+(a-1)%60,W)+2*pow(a,6,W)-2)%W===0;if(pass)fixed_patterns[i]++;if(i===0&&pass!==([1,4].includes(a%5)&&[1,10].includes(a%11)&&pow(a,6,13)===1))throw Error('11');if(i===5&&pass!==(a%10===9&&[2,9].includes(a%11)&&pow(a,6,13)===1))throw Error('13')}}
if(JSON.stringify(fixed_patterns)!=='[3456,0,0,0,0,1728]')throw Error('counts');
let free_mod11=[];for(let a=1;a<11;a++){if((pow(4*a,8,11)+pow(a,6,11))%11===1)throw Error('ell');for(let b=1;b<11;b++)if((pow(4*b,8,11)+pow(a,6,11))%11===1)free_mod11.push([a,b])}
let cutoff=2*tau(M)-2,rows=[];for(let u of [1,2,4,8,9,13,15,16])for(let v=0;v<25;v+=5){let N,a;for(let k=0;k<85;k++){let n=2*W*k,l=1+n;if(n%17===u&&n%25===v)N=n;if(a===undefined&&gcd(l,M)===1&&2*pow(l,6,17)%17===u&&(2*pow(l,6,25)-2)%25===v)a=l}let fail=[];for(let j=1;j<cutoff;j++){let t=2*tau(gcd(N-j,M));if(t>j+2)fail.push([j,t])}if(N===undefined||a===undefined)throw Error('CRT');rows.push([u,v,N,a,fail])}
let surviving_rows=rows.filter(r=>r[4].length===0).length;if(surviving_rows!==8)throw Error('rows');console.log(JSON.stringify({wheel_units,fixed_patterns,free_mod11,modulus:M,cutoff,rows,surviving_rows,parameter_classes:3456*160,surviving_parameter_classes:surviving_rows*13824}));
