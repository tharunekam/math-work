const t=1n,den=40n,thetaN=3224n; // theta=0.0003224
const ck=(x,msg)=>{if(!x)throw Error(msg);};
ck(2n*20n*thetaN*1000n<5n*3n*10000000n,'minimum class');
ck(3n*20n*thetaN*1000n<7n*3n*10000000n,'maximum class');
ck(195n*40n-1000n===170n*40n,'core');
ck((49992n-41400n)*5n>20700n*2n,'selector lower');
ck((50008n-39000n)*5n<19500n*3n,'selector upper');
ck(2n*34n-12n*5n===8n,'signed loss');
console.log(JSON.stringify({classBounds:true,rangeBounds:true,extraToMissing:"5/34",loss:"4/425"},null,2));
