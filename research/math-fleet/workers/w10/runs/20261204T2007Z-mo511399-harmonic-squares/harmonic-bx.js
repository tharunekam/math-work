function harmonicCensus(H,lo,hi,filters=true){
 if(!Number.isSafeInteger(H)||H<=0||H>10000000)throw Error("H outside checked exact Number range");
 const mods=[64,63,65,187,437,899],qr=mods.map(d=>{let q=new Uint8Array(d);for(let i=0;i<d;i++)q[(i*i)%d]=1;return q});
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
 const isqrt=j=>{if(j<2n)return j;let a=1n<<BigInt(Math.ceil(j.toString(2).length/2));for(;;){let b=(a+j/a)/2n;if(b>=a)return a;a=b;}};
 const ans={H,lo,hi,finitePrimitiveCharts:0,integerInputs:0,squareTests:0,multiMarkCharts:[],witnessCharts:[],maximumN:0};
 for(let m=lo;m<=hi&&m*m<H;m++)for(let n=m+1;n<=Math.floor(H/m);n++){const g=(m+n)%2?1:2,b=2*m*n/g;
 if(b>H||gcd(m,n)!==1)continue;
 const a=m*(m+n)/g,c=n*(m+n)/g,range=Math.floor(H/b);ans.finitePrimitiveCharts++;ans.integerInputs+=range;ans.maximumN=Math.max(ans.maximumN,n);const rr=[];
 for(let x=1;x<=range;x++){const i=1+a*x,j=1+b*x,k=1+c*x;if(!Number.isSafeInteger(k))throw Error("inexact factor");
 if(filters){let yes=true;for(let t=0;t<mods.length;t++){const d=mods[t];if(!qr[t][(((i%d)*(j%d))%d*(k%d))%d]){yes=false;break;}}if(!yes)continue;}
 ans.squareTests++;const F=BigInt(i)*BigInt(j)*BigInt(k),y=isqrt(F);if(y*y===F)rr.push({x,y:y.toString()});}
 if(rr.length){const row={m,n,a,b,c,marks:rr};ans.witnessCharts.push(row);if(rr.length>1)ans.multiMarkCharts.push(row);}}
 return ans;
}
module.exports=harmonicCensus;
