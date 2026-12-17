OPENQASM 2.0;
include "qelib1.inc";
// circuit: skinny128_s8_inplace_w12_gidney_td4
// primitive: skinny128_s8
// n_bits: 8
// model: gidney_and
// mapping: inplace_perm
// width: 12
// out_perm: 2,7,6,1,3,0,4,5
// metrics: w=12 t=32 td=4 toff=0 toff_d=0 and=8 and_dg=8 cnot=88 x=32 meas=8 fd=72 dyn_par=81 qiskit_d=89 td_x_w=48
gate gidney_and_td1 a,b,t,aux { h t; cx t,aux; cx a,t; cx b,t; cx t,a; cx t,b; t aux; tdg a; tdg b; t t; cx t,a; cx t,b; cx b,t; cx a,t; cx t,aux; h t; s t; }
qreg q[12];
creg m[1];
x q[7];
x q[6];
x q[3];
x q[2];
gidney_and_td1 q[7],q[6],q[8],q[10];
gidney_and_td1 q[3],q[2],q[9],q[11];
cx q[8],q[4];
cx q[9],q[0];
h q[8];
measure q[8] -> m[0];
if (m == 1) x q[8];
if (m == 1) cz q[7],q[6];
h q[9];
measure q[9] -> m[0];
if (m == 1) x q[9];
if (m == 1) cz q[3],q[2];
x q[7];
x q[6];
x q[3];
x q[2];
x q[2];
x q[1];
x q[4];
x q[0];
gidney_and_td1 q[2],q[1],q[8],q[10];
gidney_and_td1 q[4],q[0],q[9],q[11];
cx q[8],q[6];
cx q[9],q[5];
h q[8];
measure q[8] -> m[0];
if (m == 1) x q[8];
if (m == 1) cz q[2],q[1];
h q[9];
measure q[9] -> m[0];
if (m == 1) x q[9];
if (m == 1) cz q[4],q[0];
x q[2];
x q[1];
x q[4];
x q[0];
x q[0];
x q[3];
x q[6];
x q[5];
gidney_and_td1 q[0],q[3],q[8],q[10];
gidney_and_td1 q[6],q[5],q[9],q[11];
cx q[8],q[1];
cx q[9],q[7];
h q[8];
measure q[8] -> m[0];
if (m == 1) x q[8];
if (m == 1) cz q[0],q[3];
h q[9];
measure q[9] -> m[0];
if (m == 1) x q[9];
if (m == 1) cz q[6],q[5];
x q[0];
x q[3];
x q[6];
x q[5];
x q[5];
x q[4];
x q[1];
x q[7];
gidney_and_td1 q[5],q[4],q[8],q[10];
gidney_and_td1 q[1],q[7],q[9],q[11];
cx q[8],q[3];
cx q[9],q[2];
h q[8];
measure q[8] -> m[0];
if (m == 1) x q[8];
if (m == 1) cz q[5],q[4];
h q[9];
measure q[9] -> m[0];
if (m == 1) x q[9];
if (m == 1) cz q[1],q[7];
x q[5];
x q[4];
x q[1];
x q[7];
