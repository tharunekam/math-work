cc10=bnfcertify(b,1);if(cc10!=1,error("class-only certification failed"));print("CLASS ONLY CERTIFIED ",cc10);
full10=bnfcertify(b);if(full10!=1,error("full certification failed"));print("FULL BNF CERTIFIED ",full10);
