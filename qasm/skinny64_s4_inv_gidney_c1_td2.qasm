OPENQASM 2.0;
include "qelib1.inc";
// circuit: skinny64_s4_inv_gidney_c1_td2
// primitive: skinny64_s4_inv
// n_bits: 4
// model: gidney_and
// mapping: C1_out_of_place
// width: 12
// out_perm: identity
// metrics: w=12 t=16 td=2 toff=0 toff_d=0 and=4 and_dg=0 cnot=56 x=12 meas=0 fd=30 dyn_par=30 qiskit_d=30 td_x_w=24
gate gidney_and_td1 a,b,t,aux { h t; cx t,aux; cx a,t; cx b,t; cx t,a; cx t,b; t aux; tdg a; tdg b; t t; cx t,a; cx t,b; cx b,t; cx a,t; cx t,aux; h t; s t; }
qreg q[12];
creg m[1];
cx q[0],q[8];
cx q[2],q[8];
cx q[3],q[9];
x q[9];
x q[3];
x q[2];
gidney_and_td1 q[3],q[2],q[5],q[10];
gidney_and_td1 q[8],q[9],q[6],q[11];
x q[3];
x q[2];
x q[9];
cx q[3],q[9];
cx q[2],q[8];
cx q[0],q[8];
cx q[0],q[5];
cx q[1],q[6];
cx q[2],q[8];
cx q[5],q[8];
cx q[6],q[9];
x q[9];
x q[6];
x q[5];
gidney_and_td1 q[6],q[5],q[7],q[10];
gidney_and_td1 q[8],q[9],q[4],q[11];
x q[6];
x q[5];
x q[9];
cx q[6],q[9];
cx q[5],q[8];
cx q[2],q[8];
cx q[2],q[7];
cx q[3],q[4];
