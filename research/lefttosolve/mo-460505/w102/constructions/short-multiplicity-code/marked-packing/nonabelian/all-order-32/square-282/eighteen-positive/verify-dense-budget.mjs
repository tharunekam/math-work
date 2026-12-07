import fs from 'node:fs';
function profiles8(){let a=[];for(let r=0;r<3;r++)for(let g=0;g<=r;g++)for(let b=0;b<=r-g;b++){let j=r-g-b,m=4-r-j;for(let u=0;u<=4-r-g;u++){for(let z2=0;2*z2<=b;z2++)for(let x3=0;3*x3+z2<=u;x3++){let x2=u-z2-3*x3,x1=23-g-2*b-2*x2-3*x3,x0=40-x1-x2-x3;if(Math.min(x0,x1,x2,x3,m)<0)continue;
 let z1=b-2*z2,z0=22-z1-z2;let dense=j+x0+z0,dh=4-r-g-u,dd=g+dh;
 if(dense!==43-dd-x3||dd!==4-r-u)throw Error('identity');
 a.push([r,g,b,j,u,x0,x1,x2,x3,z0,z1,z2,dh,dd,dense]);}}}return a;}
const saved=JSON.parse(fs.readFileSync(new URL('dense-budget-profiles.json',import.meta.url),'utf8'));
const a=profiles8();if(JSON.stringify(a)!==JSON.stringify(saved.rows))throw Error('profile mismatch');
console.log('PASS full numerical dense budgets:',[0,1,2].map(r=>a.filter(x=>x[0]===r).length).join(', '));
