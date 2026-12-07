function nineTypes(r){
 const [mu,mv,d,f,C,h,tu,tv,au,av]=r,du=au+h,dv=av+h,CM=[0,1,3][C],types=[];
 for(const u of [1,2,3])for(const v of [1,2,3])types.push([u,v]);const c=Array(9).fill(0),x=Array(9).fill(0);
 let trials=0,pass=0,patterns=[];
 function subsets(i,left){if(i<9){const hi=(CM&types[i][0]&types[i][1])?0:Math.min(left,c[i]);for(let a=0;a<=hi;a++){x[i]=a;subsets(i+1,left-a);}return;}
  if(left||c[8]-x[8]<h)return;trials++;let U=h,V=h,uv=2*h;
  for(let j=0;j<9;j++)for(let k=j;k<9;k++){
   const p=j===k?c[j]*(c[j]-1)/2:c[j]*c[k],q=j===k?x[j]*(x[j]-1)/2:x[j]*x[k],
     a=types[j][0]&types[k][0],b=types[j][1]&types[k][1];
   const m=Math.max(2-Number(!!(a&1))-Number(!!(b&1)),2-Number(!!(a&2))-Number(!!(b&2)));
   uv+=p*m-q*Math.max(0,m-1);if(a!==3)U+=p;if(b!==3)V+=p;
  }
  if(U>=mu-d&&V>=mv-d&&uv>=mu+mv-2*d){pass++;patterns.push({c:[...c],x:[...x],capacity:uv});}
 }
 function parts(i,left,a,b){if(a<0||b<0||a>left||b>left)return;
 if(i===9){if(!left&&!a&&!b&&c[8]>=2*h)subsets(0,f);return;}
 for(let n=0;n<=left;n++){c[i]=n;parts(i+1,left-n,a-(types[i][0]===3?n:0),b-(types[i][1]===3?n:0));}}
 parts(0,12,du,dv);return {trials,pass,patterns};
}

const result=nineTypes([172,172,133,7,1,2,2,2,5,5]);
const want=[ [0,0,0,0,2,3,0,3,4], [1,0,0,0,1,3,0,3,4] ];
if(result.trials!==46||result.pass!==2||result.patterns.some((p,i)=>JSON.stringify(p.c)!==JSON.stringify(want[i])||JSON.stringify(p.x)!==JSON.stringify([0,0,0,0,1,3,0,3,0])||p.capacity!==79))throw Error('unexpected profile');
if(7*9+55>=133)throw Error('cover arithmetic');
console.log(JSON.stringify(result));
