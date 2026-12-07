module.exports=require('./parts.json').flatMap((_,i)=>require('./part-'+i+'/bank.json'));
