// The positive-t tables do not include these Pell branches.
const fs=require('fs');
const cut=fs.readFileSync(__dirname+'/transplant.cjs','utf8').split('const exactJSON=')[0];
const {model,layer,norm,Q,j,square}=new Function('require','__dirname',cut+'return {model,layer,norm:cliqueNormalization,Q,j,square:exact};')(require,__dirname);
for(const [t0,s0] of [[-4n,19n],[-1n,2n]]){
 let X=33n*t0+23n,s=s0;
 for(let depth=0;depth<Number(process.argv[2]);depth++){
  const t=(X-23n)/33n;if(33n*t+23n!==X||s*s!==33n*t*t+46n*t+17n)throw Error('Pell');
  const A=[1n,12n*t+7n,12n*t*t+19n*t+8n];
  const T=[t,(21n*t+13n-3n*s)/2n,4n*t+1n,(21n*t+13n+3n*s)/2n,(16n*t*t+20n*t+5n)*(144n*t**3n+276n*t*t+157n*t+24n)];
  if(new Set(A.map(String)).size===3){
   if(new Set(T.map(String)).size!==5||T.some(x=>square(A.reduce((p,a)=>p*(1n+x*a),1n))===null))throw Error('base five');
   const M=model(A.map(Q)),P=layer(M,[0n,...T].map(Q),Number(process.argv[3])),r=norm(M.roots,P.coords,Number(process.argv[4]));
   console.log(j({t,A,T,radius:Number(process.argv[3]),words:P.words,stats:r.stats,hits:r.ys}));
  }
  [X,s]=[1057n*X-6072n*s,-184n*X+1057n*s];
 }
}
